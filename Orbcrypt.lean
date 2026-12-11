/-
  Orbcrypt  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Orbcrypt.GroupAction.Basic
public import Orbcrypt.GroupAction.Canonical
public import Orbcrypt.GroupAction.CanonicalLexMin
public import Orbcrypt.GroupAction.Invariant
public import Orbcrypt.Hardness.GraphIso
public import Orbcrypt.Hardness.CodeEquivalence
public import Orbcrypt.Hardness.LinearCode
public import Orbcrypt.Hardness.GraphCode
public import Orbcrypt.Hardness.TensorAction
public import Orbcrypt.Hardness.Isotopy
public import Orbcrypt.Hardness.TensorIsotopy
public import Orbcrypt.Hardness.SquareZeroSplitting
public import Orbcrypt.Hardness.PetrankRoth.BitLayout
public import Orbcrypt.Hardness.PetrankRoth
public import Orbcrypt.Hardness.PetrankRoth.MarkerForcing
public import Orbcrypt.Hardness.PetrankRoth.Reverse
public import Orbcrypt.Hardness.GrochowQiao.PathAlgebra
public import Orbcrypt.Hardness.GrochowQiao.AlgebraWrapper
public import Orbcrypt.Hardness.GrochowQiao.StructureTensor
public import Orbcrypt.Hardness.GrochowQiao.Forward
public import Orbcrypt.Hardness.GrochowQiao.PermMatrix
public import Orbcrypt.Hardness.GrochowQiao.Manin.StructureTensor
public import Orbcrypt.Hardness.GrochowQiao.PresentArrows
public import Orbcrypt.Hardness.GrochowQiao.PathOnlyAlgebra
public import Orbcrypt.Hardness.GrochowQiao.EncoderAlgebra
public import Orbcrypt.Hardness.GrochowQiao

/-!
# Orbcrypt

Root import file. The library contains:

* `Orbcrypt.GroupAction.*` — orbits, stabilisers, canonical forms and
  invariants for finite group actions (reused by the planned group-action
  signature library).
* `Orbcrypt.Hardness.GraphIso` — digraph isomorphism (`DigraphIso`) and its
  bridge to Mathlib's `SimpleGraph` isomorphism.
* `Orbcrypt.Hardness.CodeEquivalence`, `Orbcrypt.Hardness.TensorAction` —
  codeword-set permutation equivalence, the `GL³` action on 3-tensors, and
  the statements of the reductions from graph isomorphism.
* `Orbcrypt.Hardness.LinearCode`, `Orbcrypt.Hardness.GraphCode` — linear
  codes, permutation and monomial code equivalence,
  `graphCode_reducesToLinearCE` and `graphCode_reducesToMonomialCE` (GI ≤
  permutation and monomial equivalence of linear codes over every field).
* `Orbcrypt.Hardness.PetrankRoth*` — the Petrank–Roth style encoder, both
  directions for simple graphs, and `petrankRoth_reducesToCodewordSetEquiv`.
* `Orbcrypt.Hardness.Isotopy`, `Orbcrypt.Hardness.TensorIsotopy`,
  `Orbcrypt.Hardness.SquareZeroSplitting` — tensor isomorphism of structure
  tensors gives an algebra isomorphism, and algebra isomorphisms of
  radical-square-zero algebras preserve the quiver.
* `Orbcrypt.Hardness.GrochowQiao*` — the Grochow–Qiao path-algebra encoder,
  both directions, `grochowQiao_reducesToTI` (GI ≤ TI over `ℚ`) and its
  `SimpleGraph` form `grochowQiaoEncode_simpleGraph_iff`.

Orbcrypt was originally a symmetric encryption scheme (HGOE). That scheme is
broken and its code has been removed; see `docs/CIPHER_RETROSPECTIVE.md`.
The roadmap is `docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`.
-/
