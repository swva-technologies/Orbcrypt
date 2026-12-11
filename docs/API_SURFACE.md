# API surface

Headline declarations and their status. A pull request that adds, removes,
or changes the statement of a headline declaration updates this table,
`docs/VERIFICATION_REPORT.md` and `scripts/HeadlineStatements.lean` in the
same diff.

**Status vocabulary.**

- **Proved**: no hypotheses beyond the theorem's explicit arguments and
  type-class context.
- **Proved under assumption**: carries a named hypothesis `Prop` (for
  example a hardness assumption). Every citation
  names the hypothesis.
- **Statement only**: a `def … : Prop` with no inhabitant. Never cited as a
  result.

## Reductions

| Declaration | Module | Status |
|-------------|--------|--------|
| `PetrankRoth.prEncode_forward` | `Hardness/PetrankRoth.lean` | Proved |
| `PetrankRoth.prEncode_card` | `Hardness/PetrankRoth.lean` | Proved |
| `PetrankRoth.colWeight_prEncode_at_vertex` (and `_incid`, `_marker`, `_sentinel`) | `Hardness/PetrankRoth/MarkerForcing.lean` | Proved |
| `PetrankRoth.prEncode_reverse` (simple adjacency: `IsSimpleAdj`) | `Hardness/PetrankRoth/Reverse.lean` | Proved |
| `PetrankRoth.prEncodeGraph_iff` (`SimpleGraph`, `≃g`) | `Hardness/PetrankRoth/Reverse.lean` | Proved |
| `GIReducesToCodewordSetEquiv` | `Hardness/CodeEquivalence.lean` | Proved by `PetrankRoth.petrankRoth_reducesToCodewordSetEquiv` |
| `PetrankRoth.prEncode_not_faithful_on_loops` | `Hardness/PetrankRoth/Reverse.lean` | Proved (the encoder has no reverse direction on graphs with loops) |
| `GraphCode.exists_support_eq_of_mem_code` (codewords of weight ≤ 5 have the support of one generator) | `Hardness/GraphCode.lean` | Proved |
| `GraphCode.code_iff` (`SimpleGraph`, `≃g`, any field) | `Hardness/GraphCode.lean` | Proved |
| `GIReducesToLinearCE F` (every field `F`) | `Hardness/LinearCode.lean` | Proved by `GraphCode.graphCode_reducesToLinearCE` |
| `GraphCode.code_iff_monomial` (`SimpleGraph`, `≃g`, any field) | `Hardness/GraphCode.lean` | Proved |
| `GIReducesToMonomialCE F` (every field `F`; the LESS problem) | `Hardness/LinearCode.lean` | Proved by `GraphCode.graphCode_reducesToMonomialCE` |
| `GrochowQiao.grochowQiaoEncode_forward` (digraph isomorphism ⇒ `GL³` isomorphism) | `Hardness/GrochowQiao.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_nonzero_of_pos_dim` | `Hardness/GrochowQiao/StructureTensor.lean` | Proved |
| `nonempty_algEquiv_of_isotopy` (Albert) | `Hardness/Isotopy.lean` | Proved |
| `exists_isotopy_of_areTensorIsomorphic`, `nonempty_algEquiv_of_areTensorIsomorphic` | `Hardness/TensorIsotopy.lean` | Proved |
| `SquareZeroSplitting.exists_equiv_linked_iff` (algebra isomorphisms of radical-square-zero algebras preserve the quiver) | `Hardness/SquareZeroSplitting.lean` | Proved |
| `GrochowQiao.structureTensor_encoderBasis` (the encoder is the structure tensor of `ℚ[Q]/J² × ℚ^p`) | `Hardness/GrochowQiao/EncoderAlgebra.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_reverse` | `Hardness/GrochowQiao/EncoderAlgebra.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_iff_areTensorIsomorphic` | `Hardness/GrochowQiao.lean` | Proved |
| `DigraphIsoReducesToTI` (over `ℚ`, digraphs with self-loops allowed) | `Hardness/TensorAction.lean` | Proved by `GrochowQiao.grochowQiao_reducesToTI` |
| `GrochowQiao.grochowQiaoEncode_simpleGraph_iff` (`SimpleGraph`, `≃g`) | `Hardness/GrochowQiao.lean` | Proved |

## Supporting structure

| Declaration | Module | Status |
|-------------|--------|--------|
| `DigraphIso`, `adjBool`, `digraphIso_adjBool_iff` (simple graphs are isomorphic iff their adjacency matrices are isomorphic digraphs) | `Hardness/GraphIso.lean` | Proved |
| `monoCode`, `support_monoCode`, `AreMonomialEquivalentLinear`, `areMonomialEquivalentLinear_symm`, `areMonomialEquivalentLinear_reindex_iff` | `Hardness/LinearCode.lean` | Proved |
| `permCode`, `ArePermEquivalentLinear`, `arePermEquivalentLinear_{refl,symm,trans}`, `arePermEquivalentLinear_reindex_iff` | `Hardness/LinearCode.lean` | Proved |
| `ArePermEquivalent`, `arePermEquivalent_{refl,symm,trans}` | `Hardness/CodeEquivalence.lean` | Proved |
| `PAut`, `PAutSubgroup`, `paut_equivalence_set_eq_coset` | `Hardness/CodeEquivalence.lean` | Proved |
| `tensorAction`, `AreTensorIsomorphic`, `areTensorIsomorphic_{refl,symm}` | `Hardness/TensorAction.lean` | Proved |
| `CanonicalForm`, `CanonicalForm.ofLexMin` | `GroupAction/Canonical.lean`, `GroupAction/CanonicalLexMin.lean` | Proved |

## Signatures (`TorsorSig`, on VCVio)

Paths are relative to `TorsorSig/`. The EUF-CMA theorem is an unconditional
bound: forgery probability is bounded by the success probability of an
explicit key-recovery algorithm, with challenge term `2⁻ᵗ` for `t` rounds.
Citing it as *security* of a scheme needs the assumption that key recovery is
hard for the key distribution.

| Declaration | Module | Status |
|-------------|--------|--------|
| `TorsorSig.gaSigma_perfectlyComplete` | `Sigma/Basic.lean` | Proved |
| `TorsorSig.gaSigma_speciallySound` | `Sigma/Basic.lean` | Proved |
| `TorsorSig.gaSigma_perfectHVZK` (simulator `gaSimTranscript`) | `Sigma/Basic.lean` | Proved |
| `TorsorSig.gaSigma_simCommitPredictability` (`β = k / \|G\|` when every stabiliser has at most `k` elements) | `Sigma/Basic.lean` | Proved |
| `TorsorSig.sigmaParallel_perfectlyComplete`, `_speciallySound`, `_perfectHVZK` (any Σ-protocol, `t` copies) | `Sigma/Parallel.lean` | Proved |
| `TorsorSig.sigmaParallel_simCommitPredictability` (`β ↦ β ^ t`) | `Sigma/Parallel.lean` | Proved |
| `TorsorSig.sigmaProd_*`, `TorsorSig.sigmaMap_*`, `TorsorSig.sigmaUnit_*` (the same four properties for side-by-side composition, renaming and the trivial protocol) | `Sigma/Parallel.lean` | Proved |
| `TorsorSig.restrictChallenges_perfectHVZK`, `restrictChallenges_simCommitPredictability` (special HVZK ⇒ HVZK for any restricted challenge set) | `Sigma/SpecialHVZK.lean` | Proved |
| `TorsorSig.sigmaParallel_specialHVZK`, `parallelSpecialSim_specialPredictability` (and the `sigmaUnit`/`sigmaProd`/`sigmaMap` versions) | `Sigma/SpecialHVZK.lean` | Proved |
| `TorsorSig.gaSigma_specialHVZK`, `gaSpecialSim_specialPredictability` | `Sigma/Basic.lean` | Proved |
| `TorsorSig.FixedWeight.toBits_injective`, `FixedWeight.card` (`t.choose w` challenges) | `Sigma/FixedWeight.lean` | Proved |
| `TorsorSig.gaSignature_perfectlyComplete` (`t` rounds) | `Signature.lean` | Proved |
| `TorsorSig.gaSignature_euf_cma_bound` (`t` rounds, `β = (k / \|G\|) ^ t`, challenge term `2⁻ᵗ`) | `Signature.lean` | Proved (a bound; see above) |
| `TorsorSig.gaSignatureFixedWeight_perfectlyComplete`, `gaSignatureFixedWeight_euf_cma_bound` (weight-`w` challenges, challenge term `1 / C(t, w)`) | `Signature.lean` | Proved (a bound; see above) |
| `TorsorSig.mkSigma_speciallySound` (into the multi-target relation `mkCollision`), `mkSigma_perfectlyComplete`, `mkSigma_specialHVZK` (on honest witnesses `mkHonest`), `mkSpecialSim_specialPredictability` | `Sigma/MultiKey.lean` | Proved |
| `TorsorSig.sigmaRelabel`, `sigmaParallel_sigmaRelabel`, `perfectlyCompleteOn_of_sigmaRelabel`, `hvzkOn_of_sigmaRelabel` (relabelling a protocol's relation) | `Sigma/MultiKey.lean` | Proved |
| `TorsorSig.SparseChallenge.toDigits_injective`, `SparseChallenge.card` (`C(t, w) · n ^ w` challenges) | `Sigma/FixedWeight.lean` | Proved |
| `TorsorSig.mkSignature_perfectlyComplete`, `mkSignature_euf_cma_bound` (`s` keys, challenge term `s⁻ᵗ`) | `Signature.lean` | Proved (a bound on the multi-target problem) |
| `TorsorSig.mkSignatureSparse_perfectlyComplete`, `mkSignatureSparse_euf_cma_bound` (LESS shape, challenge term `1 / (C(t, w) · n ^ w)`) | `Signature.lean` | Proved (a bound on the multi-target problem) |
| `TorsorSig.canonSigma_perfectlyComplete`, `canonSigma_speciallySound`, `canonSigma_perfectHVZK`, `canonSigma_simCommitPredictability`, `canonSigma_specialHVZK`, `canonSpecialSim_specialPredictability` (commitments are canonical forms under a second, commuting action `H`; `k` bounds `\|{g \| g • x ∈ H • x}\|`) | `Sigma/Canonical.lean` | Proved |
| `TorsorSig.canonSignature_perfectlyComplete`, `canonSignature_euf_cma_bound` (challenge term `2⁻ᵗ`), `canonSignatureFixedWeight_perfectlyComplete`, `canonSignatureFixedWeight_euf_cma_bound` (challenge term `1 / C(t, w)`) | `Signature.lean` | Proved (a bound on finding `g` with `g • x₀ ∈ H • x₁`) |
| `TorsorSig.mkCanonSigma_perfectlyComplete`, `mkCanonSigma_specialHVZK` (on honest witnesses `mkCanonHonest`), `mkCanonSigma_speciallySound` (into `mkCanonCollision`: `i ≠ j` and `g` with `g • x_i ∈ H • x_j`), `mkCanonSpecialSim_specialPredictability`, `mkCanonHonest_of_supportRel` (keys are canonical forms) | `Sigma/CanonicalMultiKey.lean` | Proved |
| `TorsorSig.mkCanonSignature_perfectlyComplete`, `mkCanonSignature_euf_cma_bound` (challenge term `s⁻ᵗ`), `mkCanonSignatureSparse_perfectlyComplete`, `mkCanonSignatureSparse_euf_cma_bound` (the LESS shape: `n + 1` canonical keys, canonical commitments, challenge term `1 / (C(t, w) · n ^ w)`) | `Signature.lean` | Proved (a bound on the multi-target problem modulo `H`) |
| `LESS.gaussJordan` (computable Gauss–Jordan elimination; rows stored as vectors, `gaussJordanRows`, `view_elimUpToVec`), `gaussJordan_isRREF`, `rowSpace_gaussJordan`, `FullRank.gaussJordan_eq_rref` (it computes `rref`), `gaussJordanCanonicalForm` (a computable canonical form equal to `rrefCanonicalForm`) | `LESS/Gauss.lean` | Proved |
| `LESS.IsRREFWith.eq_of_rowSpace_eq` (uniqueness of the RREF), `LESS.exists_isRREFWith_rowSpace_eq` (every `k`-dimensional code has a `k`-row RREF generator matrix), `LESS.rrefCanonicalForm` (the RREF as a canonical form for `GL k` on full-rank matrices, defined by choice), `isRREF_rref`, `rref_eq_of_isRREF` (any RREF generator matrix of the code is `rref`) | `LESS/RREF.lean` | Proved |
| `LESS.Monomial` (group), `Monomial.toLinearEquiv`, `LESS.FullRank` (full-rank generator matrices, preserved by both actions), `FullRank.areMonomialEquivalentLinear_of_mem_orbit`, `LESS.smulCommClass_monomial_gl`, `rowSpace_monomial_smul`, `rowSpace_gl_smul`, `areMonomialEquivalentLinear_of_mem_orbit` | `LESS/Monomial.lean` | Proved |
| `LESS.exists_gl_smul_eq_of_rowSpace_eq`, `FullRank.exists_mem_orbit_of_areMonomialEquivalentLinear` (bases of the same code differ by `GL`) | `LESS/Monomial.lean` | Proved |
| `LESS.exists_canonRel_iff_areMonomialEquivalentLinear` (key recovery ⇔ monomial code equivalence, full rank), `LESS.areMonomialEquivalentLinear_of_canonRel` (a key-recovery witness is a monomial code equivalence), `lessSignature_euf_cma_bound`, `lessSignatureFixedWeight_euf_cma_bound` | `LESS/Instance.lean` | Proved (a bound on finding a monomial `g` with `g • M₀` a change of basis of `M₁`) |
| `LESS.exists_mkCanonCollision_iff` (multi-key recovery ⇔ two of the public codes are monomially equivalent), `lessSignatureMultiKey_euf_cma_bound` (`r + 1` keys, sparse challenges) | `LESS/Instance.lean` | Proved (a bound on finding two monomially equivalent public codes and an equivalence) |
| `TorsorSig.mkSelfReduction_bound` (multi-target success ≤ 2 · two-key success of the named reduction `mkSelfReduction`) | `MultiTarget.lean` | Proved |
| `TorsorSig.mkSignature_euf_cma_twoKey_bound`, `mkSignatureSparse_euf_cma_twoKey_bound` (the multi-key bounds on the two-key problem of `gaGenerable`, factor `2`) | `MultiTarget.lean` | Proved (a bound on the two-key problem, as for `gaSignature`) |

No declaration listed here is Statement only.
