<!--
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-->

# Torsor

**Mechanised isomorphism reductions and verified group-action cryptography in Lean 4.**

Torsor (formerly Orbcrypt) is a Lean 4 / Mathlib development with two goals.
Its Lean library is `TorsorLib`, because Mathlib already defines a `Torsor`
class.

1. **Isomorphism reductions.** Machine-checked many-one reductions from
   graph isomorphism (GI) to tensor isomorphism (TI, via Grochow–Qiao) and
   to permutation code equivalence (CE, via Petrank–Roth style incidence
   codes), in both
   directions and without hypotheses.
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
| Group-action signatures | — | Not started (Phase 2) |

"Proved" means no hypotheses beyond the theorem's arguments. "Statement
only" means a `Prop` with no inhabitant yet; it is never cited as a result.
See [`docs/API_SURFACE.md`](docs/API_SURFACE.md).

---

## History: Orbcrypt the cipher

Orbcrypt began as a symmetric encryption scheme, *Hidden-Group Orbit
Encryption* (HGOE): a message was an orbit of a secret permutation group
and a ciphertext a random element of that orbit. **The scheme is broken.**
Low-degree invariants separate the orbits without knowledge of the group:
a one-ciphertext overlap test wins about 92% of the time at the proposed
parameters, and with about n encryption queries an affine-hull test wins
with certainty. The formal security chain was also vacuous: its
assumption quantified over unbounded distinguishers and so was false for
every ε < 1. The cipher code was removed in December 2026; the full
account, including two false claims in the old design document, is in
[`docs/CIPHER_RETROSPECTIVE.md`](docs/CIPHER_RETROSPECTIVE.md). Nothing in
this repository should be used to encrypt anything.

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
scripts/                   environment setup, axiom audit, statement freeze,
                           hypothesis-consumption gate
docs/                      plan, specification, reductions, API surface,
                           verification report, cipher retrospective
```

## License

MIT; see [`LICENSE`](LICENSE).
