#
# Orbcrypt  - Symmetry Keyed Encryption
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#

##############################################################################
##
## orbcrypt_keygen.g — HGOE Key Generation (7-stage pipeline)
##
## Implements the full HGOE.Setup(1^lambda) pipeline from docs/DEVELOPMENT.md §6.2.1:
##   Stage 1: Parameter derivation
##   Stage 2: Quasi-cyclic code generation
##   Stage 3: Automorphism group computation (PAut via GUAVA)
##   Stage 4: Orbit representative harvesting
##   Stage 5: Lookup table construction
##   Stage 6: Secret key assembly
##   Stage 7: Public parameter assembly
##
## Bitstring representation: A bitstring of length n with Hamming weight w is
## stored as a SORTED list of w position indices (the "support set"), i.e. the
## set of positions where the bit is 1. Example: [0,1,0,1,1] -> [2,4,5].
## The permutation group S_n acts on these via OnSets: g . S = {g(i) : i in S}.
##
## Dependencies: GAP 4.12+, packages: images (>=1.3.0), GUAVA (>=3.15), IO
##
##############################################################################

LoadPackage("GUAVA");;
LoadPackage("images");;

##############################################################################
## Bitstring Representation Utilities
##############################################################################

#' SupportToList(support, n) — Convert support set to list representation.
#' E.g., SupportToList([2,4,5], 5) -> [0,1,0,1,1].
SupportToList := function(support, n)
    local bits, pos;
    bits := ListWithIdenticalEntries(n, 0);
    for pos in support do
        if pos < 1 or pos > n then
            Error("SupportToList: support position ", pos,
                  " is out of range [1..", n, "]");
        fi;
        bits[pos] := 1;
    od;
    return bits;
end;;

#' ListToSupport(bits) — Convert list representation to support set.
#' E.g., ListToSupport([0,1,0,1,1]) -> [2,4,5].
ListToSupport := function(bits)
    return Filtered([1..Length(bits)], i -> bits[i] = 1);
end;;

#' HammingWeight(x) — Compute Hamming weight of a support-set bitstring.
#' For support sets, the weight is just the length of the set.
HammingWeight := function(x)
    return Length(x);
end;;

#' HammingWeightList(bits) — Compute Hamming weight of a list-form bitstring.
HammingWeightList := function(bits)
    return Number(bits, b -> b = 1);
end;;

##############################################################################
## Cryptographic RNG Seeding
##############################################################################
##
## SECURITY RATIONALE. GAP's GlobalMersenneTwister — the source used by both
## `Random` (base-point sampling, circulant key material) and, after its first
## draw, by `PseudoRandom` (the per-encapsulation group element) — is
## initialised to a FIXED constant at every process start. Without reseeding,
## two fresh `gap` processes emit byte-identical "random" output, which would
## make every Orbcrypt secret key and ciphertext predictable to anyone who can
## run the same script. The key-generation and encapsulation entry points
## therefore reseed the global RNG from operating-system entropy BY DEFAULT
## (see `OrbcryptEnsureSeeded`).
##
## TRADE-OFF. Because seeding is from OS entropy by default, runs are no longer
## reproducible across processes: the committed benchmark CSVs and any test
## that prints concrete random values will differ run-to-run. This is the
## intended posture (unpredictable keys take precedence over reproducibility).
## For a reproducible run (e.g. regenerating a fixed benchmark), set
## `OrbcryptRNGState.seeded := true;` before the first keygen call to suppress
## reseeding and then `Reset(GlobalMersenneTwister, <fixed-seed>);` manually.
##############################################################################

#' OrbcryptRNGState — module-level flag tracking whether this GAP process has
#' already reseeded its global RNG from OS entropy. A mutable record so the
#' field can be updated without `MakeReadWriteGlobal`.
OrbcryptRNGState := rec( seeded := false );;

#' OrbcryptSeedFromEntropy() — Reseed GAP's GlobalMersenneTwister from
#' operating-system entropy and return the integer seed used.
#'
#' Harvests 32 bytes (256 bits) from /dev/urandom and folds in the wall-clock
#' time and runtime as defence-in-depth, so the seed is never zero and never
#' constant across processes even if the entropy source is unavailable. The
#' entropy is read through a short shell pipeline into a temporary file rather
#' than via `InputTextFile`, because a direct read of the /dev/urandom
#' character device blocks under some GAP builds.
OrbcryptSeedFromEntropy := function()
    local seedFile, seedStr, seed, i, dt;

    seedFile := Filename(DirectoryTemporary(), "orbcrypt_entropy");
    Exec(Concatenation(
        "head -c 32 /dev/urandom 2>/dev/null | od -An -tx1 | tr -d \" \\n\" > ",
        seedFile));

    seed := 0;
    if IsExistingFile(seedFile) then
        seedStr := StringFile(seedFile);
        if seedStr <> fail and Length(seedStr) > 0 then
            seed := IntHexString(seedStr);
        fi;
    fi;

    # Defence-in-depth: fold in wall-clock time + runtime so the seed is never
    # zero and never constant across processes even if /dev/urandom was empty.
    dt := CurrentDateTimeString();
    for i in [1..Length(dt)] do
        seed := seed * 131 + INT_CHAR(dt[i]);
    od;
    seed := (seed + Runtime() + 1) * 2654435761;

    Reset(GlobalMersenneTwister, seed);
    return seed;
end;;

#' OrbcryptEnsureSeeded() — Reseed the global RNG from OS entropy once per
#' process. Idempotent: later calls in the same process are no-ops because the
#' Mersenne Twister state has already advanced unpredictably. Called by the
#' key-generation and encapsulation entry points so callers get OS-seeded
#' randomness by default.
OrbcryptEnsureSeeded := function()
    if not OrbcryptRNGState.seeded then
        OrbcryptSeedFromEntropy();
        OrbcryptRNGState.seeded := true;
    fi;
end;;

##############################################################################
## Stage 1 — Parameter Derivation
##############################################################################

#' HGOEParams(lambda) — Derive HGOE parameters from security parameter.
#'
#' @param lambda  Security parameter (e.g. 80, 128, 192, 256).
#' @return  Record with fields: lambda, b, ell, n, k, w.
#'
#' Uses block length b=8 and ell = Ceil(lambda / Log2(b)) = Ceil(lambda/3).
#' n = b * ell, k = floor(n/2), w = floor(n/2).
#'
HGOEParams := function(lambda)
    local b, ell, n, k, w;

    b   := 8;
    ell := Int(lambda / 3);
    if lambda mod 3 <> 0 then
        ell := ell + 1;
    fi;
    n := b * ell;
    k := Int(n / 2);
    w := Int(n / 2);

    return rec(
        lambda := lambda,
        b      := b,
        ell    := ell,
        n      := n,
        k      := k,
        w      := w
    );
end;;

##############################################################################
## Stage 2 — Quasi-Cyclic Code Generation
##############################################################################

#' RandomCirculantMatrix(b, F) — Generate a random b x b circulant matrix
#' over the field F.
RandomCirculantMatrix := function(b, F)
    local firstRow, mat, i, j;

    firstRow := List([1..b], i -> Random(F));
    mat := NullMat(b, b, F);
    for i in [1..b] do
        for j in [1..b] do
            mat[i][j] := firstRow[((j - i) mod b) + 1];
        od;
    od;

    return mat;
end;;

#' HGOEGenerateCode(params) — Generate a permutation group for HGOE.
#'
#' Stages 2-3 of the HGOE pipeline. Uses the block-cyclic wreath-product
#' construction by default, which provides |G| = b^ell >= 2^lambda with
#' instant computation.
#'
#' The full QC code + PAut approach (docs/DEVELOPMENT.md §6.2.1) is available
#' via HGOEGenerateCodeQC() but is impractically slow in GAP's GUAVA
#' package for n > 20. A production implementation would use optimized
#' C/C++ code for PAut computation (Leon's algorithm or partition
#' backtracking). See Phase 14 for optimization plans.
#'
HGOEGenerateCode := function(params)
    return HGOEFallbackGroup(params);
end;;

#' HGOEGenerateCodeQC(params) — Full QC code approach (slow, for small n only).
#'
#' Tries up to 5 random QC codes; falls back to wreath-product if none
#' achieve |G| >= 2^lambda. WARNING: GUAVA's AutomorphismGroup is very
#' slow for n > 20. Use only for validation at small parameter sizes.
#'
HGOEGenerateCodeQC := function(params)
    local F, b, ell, n, k, genMat, blocks, i, j, bi, bj,
          code, G, groupOrder, log2Order, attempt;

    F := GF(2);
    b := params.b;
    ell := params.ell;
    n := params.n;
    k := params.k;

    for attempt in [1..5] do
        blocks := List([1..ell], i -> RandomCirculantMatrix(b, F));

        genMat := NullMat(k, n, F);
        for i in [1..k] do
            for j in [1..n] do
                bi := Int((i - 1) / b) + 1;
                bj := Int((j - 1) / b) + 1;
                if bi <= ell and bj <= ell then
                    genMat[i][j] := blocks[((bi + bj - 2) mod ell) + 1]
                                    [((i - 1) mod b) + 1]
                                    [((j - 1) mod b) + 1];
                fi;
            od;
        od;

        if RankMat(genMat) < k then
            continue;
        fi;

        code := GeneratorMatCode(genMat, F);
        G := AutomorphismGroup(code);
        groupOrder := Size(G);
        log2Order := Log2(Float(groupOrder));

        if log2Order >= Float(params.lambda) then
            return rec(
                genMat     := genMat,
                code       := code,
                G          := G,
                groupOrder := groupOrder,
                log2Order  := log2Order,
                attempt    := attempt
            );
        fi;
    od;

    return HGOEFallbackGroup(params);
end;;

##############################################################################
## Fallback Group Construction
##############################################################################

#' HGOEFallbackGroup(params) — Fallback when QC codes don't yield large
#' enough automorphism groups. Uses cyclic shifts within blocks.
#' Produces |G| = b^ell >= 2^(3*ell) >= 2^lambda. Acceptable for
#' benchmarking but NOT cryptographically valid.
#'
#' SECURITY WARNING. This group is INTRANSITIVE for ell >= 3: it only links
#' blocks 1 and 2 (via one block-transposition) while blocks 3..ell are
#' permuted only within themselves. Consequently the per-block Hamming-weight
#' vector — e.g. (wt(block1)+wt(block2), wt(block3), ..., wt(block_ell)) — is a
#' G-invariant that is CONSTANT on every orbit and DIFFERS between orbits. An
#' adversary who does not know G can compute it in O(n) time and distinguish
#' ciphertexts, which is exactly the separating-invariant break the scheme is
#' meant to resist (cf. docs/COUNTEREXAMPLE.md). Test 7 ("weight defense") only
#' covers TOTAL weight and does not detect this per-block leak; see
#' `TestPerBlockWeightLeak` in orbcrypt_test.g, which exhibits it. Producing a
#' transitive/primitive group that kills low-degree invariants is the open
#' research problem and is out of scope for this fallback.
HGOEFallbackGroup := function(params)
    local n, b, ell, G, gens, i, cyc, perm_list, groupOrder, log2Order;

    n := params.n;
    b := params.b;
    ell := params.ell;
    gens := [];

    for i in [1..ell] do
        # Cyclic shift of block i: positions ((i-1)*b+1) .. (i*b)
        perm_list := [1..n];
        perm_list[(i-1)*b + 1] := (i-1)*b + b;
        for cyc in [2..b] do
            perm_list[(i-1)*b + cyc] := (i-1)*b + cyc - 1;
        od;
        Add(gens, PermList(perm_list));
    od;

    # Add block transposition for extra structure
    if ell >= 2 then
        perm_list := [1..n];
        for cyc in [1..b] do
            perm_list[cyc] := b + cyc;
            perm_list[b + cyc] := cyc;
        od;
        Add(gens, PermList(perm_list));
    fi;

    G := Group(gens);
    groupOrder := Size(G);
    log2Order := Log2(Float(groupOrder));

    return rec(
        genMat     := fail,
        code       := fail,
        G          := G,
        groupOrder := groupOrder,
        log2Order  := log2Order,
        attempt    := -1
    );
end;;

##############################################################################
## Stage 4 — Orbit Representative Harvesting
##############################################################################

#' RandomWeightWSupport(n, w) — Sample a random weight-w support set.
#' Returns a sorted list of w positions from {1..n} chosen uniformly.
RandomWeightWSupport := function(n, w)
    local positions, i, j, tmp;

    if w < 0 or w > n then
        Error("RandomWeightWSupport: weight w=", w,
              " must satisfy 0 <= w <= n=", n);
    fi;

    # Fisher-Yates partial shuffle
    positions := [1..n];
    for i in [1..w] do
        j := Random([i..n]);
        tmp := positions[i];
        positions[i] := positions[j];
        positions[j] := tmp;
    od;

    return Set(positions{[1..w]});
end;;

#' HGOEHarvestReps(G, n, w, numReps) — Harvest distinct orbit representatives
#' using canonical images under G via the images package.
HGOEHarvestReps := function(G, n, w, numReps)
    local reps, canonImages, canonSet, x, cx, samples, maxSamples;

    reps := [];
    canonImages := [];
    canonSet := [];
    samples := 0;
    maxSamples := numReps * 200;

    while Length(reps) < numReps and samples < maxSamples do
        samples := samples + 1;
        x := RandomWeightWSupport(n, w);
        cx := CanonicalImage(G, x, OnSets);

        if not cx in canonSet then
            Add(reps, x);
            Add(canonImages, cx);
            Add(canonSet, cx);
        fi;
    od;

    if Length(reps) < numReps then
        Print("WARNING: Found ", Length(reps), "/", numReps,
              " distinct orbits (", samples, " samples)\n");
    fi;

    return rec(
        reps        := reps,
        canonImages := canonImages,
        numFound    := Length(reps),
        samples     := samples
    );
end;;

##############################################################################
## Stages 5-7 — Assembly
##############################################################################

#' HGOEKeygen(params, numMessages) — Full HGOE key generation pipeline.
HGOEKeygen := function(params, numMessages)
    local codeResult, G, harvest, lookupTable, i, sk, pk;

    # Reseed the global RNG from OS entropy so the group/circulant key material
    # and harvested reps are unpredictable across processes (see the
    # "Cryptographic RNG Seeding" section above).
    OrbcryptEnsureSeeded();

    # Stages 2-3: Generate code and compute automorphism group
    codeResult := HGOEGenerateCode(params);
    G := codeResult.G;

    Print("Key generation: |G| = ", codeResult.groupOrder,
          " (log2 = ", codeResult.log2Order, ")\n");

    # Stage 4: Harvest orbit representatives
    harvest := HGOEHarvestReps(G, params.n, params.w, numMessages);

    Print("Harvested ", harvest.numFound, " distinct orbits ",
          "from ", harvest.samples, " samples\n");

    if harvest.numFound = 0 then
        Error("HGOEKeygen: harvested 0 orbit representatives; increase ",
              "numMessages/maxSamples or check the group G");
    fi;

    # Stage 5: Build lookup table (canonical image -> message index)
    lookupTable := NewDictionary(harvest.canonImages[1], true);
    for i in [1..harvest.numFound] do
        AddDictionary(lookupTable, harvest.canonImages[i], i);
    od;

    # Stages 6-7: Assemble secret and public keys
    sk := rec(
        G           := G,
        lookupTable := lookupTable,
        canonImages := harvest.canonImages,
        n           := params.n,
        w           := params.w,
        keyDerive   := function(canon) return canon; end
    );

    pk := rec(
        n        := params.n,
        w        := params.w,
        numMsgs  := harvest.numFound,
        reps     := harvest.reps
    );

    return rec(
        sk       := sk,
        pk       := pk,
        params   := params,
        metadata := rec(
            groupOrder  := codeResult.groupOrder,
            log2Order   := codeResult.log2Order,
            numGens     := Length(GeneratorsOfGroup(G)),
            attempt     := codeResult.attempt,
            harvestCost := harvest.samples
        )
    );
end;;

##############################################################################
## KEM Key Generation (single base point)
##############################################################################

#' HGOEKEMKeygen(params) — Generate a KEM key (single base point).
HGOEKEMKeygen := function(params)
    local codeResult, G, x, cx;

    # Reseed from OS entropy: the base point `x` is the KEM secret and must be
    # unpredictable across processes (see "Cryptographic RNG Seeding" above).
    OrbcryptEnsureSeeded();

    codeResult := HGOEGenerateCode(params);
    G := codeResult.G;

    x := RandomWeightWSupport(params.n, params.w);
    cx := CanonicalImage(G, x, OnSets);

    return rec(
        sk := rec(
            G          := G,
            basePoint  := x,
            canonBase  := cx,
            n          := params.n,
            w          := params.w,
            keyDerive  := function(canon) return canon; end
        ),
        basePoint := x,
        metadata  := rec(
            groupOrder  := codeResult.groupOrder,
            log2Order   := codeResult.log2Order,
            numGens     := Length(GeneratorsOfGroup(G)),
            attempt     := codeResult.attempt
        )
    );
end;;

Print("orbcrypt_keygen.g loaded successfully.\n");;
