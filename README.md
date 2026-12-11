<!--
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-->

# Torsor

**Mechanised isomorphism reductions and verified group-action cryptography in Lean 4.**

Torsor is a Lean 4 / Mathlib development with two goals. Its Lean library is
`TorsorLib`, because Mathlib already defines a `Torsor` class.

> Torsor began as Orbcrypt, a symmetric cipher (HGOE) that turned out to be
> broken and was removed in December 2026; see
> [`docs/CIPHER_RETROSPECTIVE.md`](docs/CIPHER_RETROSPECTIVE.md). Nothing in
> this repository should be used to encrypt anything.

1. **Isomorphism reductions.** Machine-checked many-one reductions from
   graph isomorphism (GI) to tensor isomorphism (TI, via Grochow–Qiao) and
   to permutation and monomial equivalence of linear codes (CE, via
   Petrank–Roth style incidence codes), in both directions and without
   hypotheses.
2. **Group-action signatures.** A verified library of LESS-style
   identification and signature schemes built on group actions, on top of
   [VCVio](https://github.com/Verified-zkEVM/VCV-io): Σ-protocol,
   multi-key and parallel repetition, Fiat–Shamir with an EUF-CMA bound in
   the random-oracle model, canonical-form compression, and a
   code-equivalence instance.

**Structure.** This repository is the core library: the group-action
interface and assumptions, the generic Σ-protocol and Fiat–Shamir results,
and the isomorphism reductions. Applications go in downstream repositories
that depend on it. LESS/MEDS specification checking starts here as a separate
`lean_lib` and moves to its own repository once the core interfaces are
stable. Isogeny protocols (CSIDH key exchange, CSI-FiSh, threshold and ring
signatures) will be built in a separate repository against a tagged release.

The plan, with milestones, module structure and risks, is
[`docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`](docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md).

---

## Status

Zero `sorry`, zero custom axioms. Every declaration depends only on
`propext`, `Classical.choice` and `Quot.sound` (checked in CI by
`scripts/AxiomAudit.lean`).

| Result | Lean | Status |
|--------|------|--------|
| GI ≤ codeword-set equivalence for simple graphs, both directions | `PetrankRoth.petrankRoth_reducesToCodewordSetEquiv` | Proved |
| The same encoder on directed graphs with loops | `PetrankRoth.prEncode_not_faithful_on_loops` | Proved that no reverse direction holds (loops are forgotten) |
| GI ≤ permutation equivalence of linear codes, over every field | `GraphCode.graphCode_reducesToLinearCE` | Proved |
| GI ≤ monomial equivalence of linear codes (the LESS problem), over every field | `GraphCode.graphCode_reducesToMonomialCE` | Proved |
| GI ≤ TI, forward direction at the `GL³` level | `GrochowQiao.grochowQiaoEncode_forward` | Proved |
| `GL³`-isomorphic structure tensors ⇒ isomorphic unital algebras (via Albert's isotopy theorem) | `nonempty_algEquiv_of_areTensorIsomorphic` | Proved |
| GI ≤ TI, reverse direction | `GrochowQiao.grochowQiaoEncode_reverse` | Proved |
| GI ≤ TI over `ℚ` (digraphs with self-loops), both directions | `GrochowQiao.grochowQiao_reducesToTI` | Proved |
| GI ≤ TI over `ℚ` for Mathlib simple graphs | `GrochowQiao.grochowQiaoEncode_simpleGraph_iff` | Proved |
| Group-action Σ-protocol (one-bit challenge): completeness, special soundness, perfect HVZK, commitment predictability `k / \|G\|` | `TorsorSig.gaSigma_perfectlyComplete`, `gaSigma_speciallySound`, `gaSigma_perfectHVZK`, `gaSigma_simCommitPredictability` | Proved |
| Parallel repetition of any VCVio Σ-protocol keeps all four properties; predictability `β` becomes `β ^ t` | `TorsorSig.sigmaParallel_*` | Proved |
| Group-action Fiat–Shamir signature with `t` rounds: VCVio's EUF-CMA bound in the random-oracle model, challenge term `2⁻ᵗ` | `TorsorSig.gaSignature_euf_cma_bound` | Proved; it bounds forgery by key recovery, so security is under the assumption that key recovery is hard for the key distribution |
| The same with LESS-style fixed-weight challenges (weight-`w` subsets of `t` rounds), challenge term `1 / C(t, w)`; HVZK via special HVZK | `TorsorSig.gaSignatureFixedWeight_euf_cma_bound` | Proved, with the same caveat |
| Multi-key signatures (`s` public keys, challenges `Fin t → Fin s`), challenge term `s⁻ᵗ`; and the LESS shape (`n + 1` keys, `w` rounds each opened against a nonzero key), challenge term `1 / (C(t, w) · nʷ)` | `TorsorSig.mkSignature_euf_cma_bound`, `mkSignatureSparse_euf_cma_bound` | Proved (VCVio is pinned to a fork carrying the generated-key HVZK patch until it merges upstream); it bounds forgery by the multi-target problem (find an element carrying one public key to another), so security is under the assumption that this is hard |
| Signatures whose commitments are canonical forms under a second, commuting action `H` (as LESS commits to a code up to a change of basis), `t` rounds and fixed weight | `TorsorSig.canonSignature_euf_cma_bound`, `canonSignatureFixedWeight_euf_cma_bound` | Proved; security is under the assumption that finding `g` with `g • x₀` in the `H`-orbit of `x₁` is hard for the key distribution |
| LESS instance, one key: the monomial group acting on full-rank `k × n` generator matrices, commitments modulo change of basis (`GL k`); key recovery is exactly monomial equivalence of the two codes | `LESS.lessSignature_euf_cma_bound`, `lessSignatureFixedWeight_euf_cma_bound`, `exists_canonRel_iff_areMonomialEquivalentLinear` | Proved; security is under the assumption that monomial code equivalence is hard for the key distribution |
| The reduced row echelon form is a canonical form for change of basis on full-rank generator matrices (unique, and exists for every code) | `LESS.IsRREFWith.eq_of_rowSpace_eq`, `LESS.exists_isRREFWith_rowSpace_eq`, `LESS.rrefCanonicalForm` | Proved |
| Gauss–Jordan elimination computes the RREF, giving a computable canonical form | `LESS.FullRank.gaussJordan_eq_rref`, `LESS.gaussJordanCanonicalForm` | Proved |
| The LESS shape: `n + 1` public keys given as canonical forms, canonical commitments, `w` rounds each opened against a nonzero key; for codes, key recovery is finding two monomially equivalent public codes | `TorsorSig.mkCanonSignatureSparse_euf_cma_bound`, `LESS.lessSignatureMultiKey_euf_cma_bound`, `LESS.exists_mkCanonCollision_iff` | Proved; security is under the assumption that this multi-target code equivalence problem is hard for the key distribution |
| Random self-reduction: the multi-target problem is at most twice as easy as the two-key problem (given `(x₀, g • x₀)`, find `g'` with `g' • x₀ = g • x₀`), so the multi-key bounds hold on the same problem as the one-key signature | `TorsorSig.mkSelfReduction_bound`, `mkSignature_euf_cma_twoKey_bound`, `mkSignatureSparse_euf_cma_twoKey_bound` | Proved; security is under the assumption that the two-key problem is hard for the key distribution |

"Proved" means no hypotheses beyond the theorem's arguments. "Statement
only" means a `Prop` with no inhabitant yet; it is never cited as a result.
See [`docs/API_SURFACE.md`](docs/API_SURFACE.md).

---

## Building

```bash
./scripts/setup_lean_env.sh            # elan + Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get                     # Mathlib build cache
lake build                             # whole library
lake build TorsorLib.Hardness.PetrankRoth   # one module
lake env lean scripts/AxiomAudit.lean      # axiom audit
lake env lean scripts/HeadlineStatements.lean  # statement freeze
```

Toolchain: Lean `v4.36.0`, Mathlib `fc4f59e` (tag `v4.36.0`), the pin
VCVio uses.

## Layout

```
TorsorLib/GroupAction/      orbits, stabilisers, canonical forms, invariants
TorsorLib/Hardness/         codeword-set equivalence, GL³ tensor action,
                           Petrank–Roth and Grochow–Qiao encoders and proofs
TorsorSig/                 group-action Σ-protocols and Fiat–Shamir signatures (VCVio)
LESS/                      LESS instance: monomial action, RREF, Gauss–Jordan
paper/signatures/          draft paper on the signature library
scripts/                   environment setup, axiom audit, statement freeze,
                           hypothesis-consumption gate
docs/                      plan, specification, reductions, API surface,
                           verification report, cipher retrospective
```

## License

MIT; see [`LICENSE`](LICENSE).
