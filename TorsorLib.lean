/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import TorsorLib.GroupAction.Basic
public import TorsorLib.GroupAction.Canonical
public import TorsorLib.GroupAction.CanonicalLexMin
public import TorsorLib.GroupAction.Invariant
public import TorsorLib.Hardness.GraphIso
public import TorsorLib.Hardness.CodeEquivalence
public import TorsorLib.Hardness.LinearCode
public import TorsorLib.Hardness.GraphCode
public import TorsorLib.Hardness.TensorAction
public import TorsorLib.Hardness.Isotopy
public import TorsorLib.Hardness.TensorIsotopy
public import TorsorLib.Hardness.SquareZeroSplitting
public import TorsorLib.Hardness.PetrankRoth.BitLayout
public import TorsorLib.Hardness.PetrankRoth
public import TorsorLib.Hardness.PetrankRoth.MarkerForcing
public import TorsorLib.Hardness.PetrankRoth.Reverse
public import TorsorLib.Hardness.GrochowQiao.PathAlgebra
public import TorsorLib.Hardness.GrochowQiao.AlgebraWrapper
public import TorsorLib.Hardness.GrochowQiao.StructureTensor
public import TorsorLib.Hardness.GrochowQiao.Forward
public import TorsorLib.Hardness.GrochowQiao.PermMatrix
public import TorsorLib.Hardness.GrochowQiao.Manin.StructureTensor
public import TorsorLib.Hardness.GrochowQiao.PresentArrows
public import TorsorLib.Hardness.GrochowQiao.PathOnlyAlgebra
public import TorsorLib.Hardness.GrochowQiao.EncoderAlgebra
public import TorsorLib.Hardness.GrochowQiao

/-!
# TorsorLib

Root import file. The library contains:

* `TorsorLib.GroupAction.*` — orbits, stabilisers, canonical forms and
  invariants for finite group actions (reused by the planned group-action
  signature library).
* `TorsorLib.Hardness.GraphIso` — digraph isomorphism (`DigraphIso`) and its
  bridge to Mathlib's `SimpleGraph` isomorphism.
* `TorsorLib.Hardness.CodeEquivalence`, `TorsorLib.Hardness.TensorAction` —
  codeword-set permutation equivalence, the `GL³` action on 3-tensors, and
  the statements of the reductions from graph isomorphism.
* `TorsorLib.Hardness.LinearCode`, `TorsorLib.Hardness.GraphCode` — linear
  codes, permutation and monomial code equivalence,
  `graphCode_reducesToLinearCE` and `graphCode_reducesToMonomialCE` (GI ≤
  permutation and monomial equivalence of linear codes over every field).
* `TorsorLib.Hardness.PetrankRoth*` — the Petrank–Roth style encoder, both
  directions for simple graphs, and `petrankRoth_reducesToCodewordSetEquiv`.
* `TorsorLib.Hardness.Isotopy`, `TorsorLib.Hardness.TensorIsotopy`,
  `TorsorLib.Hardness.SquareZeroSplitting` — tensor isomorphism of structure
  tensors gives an algebra isomorphism, and algebra isomorphisms of
  radical-square-zero algebras preserve the quiver.
* `TorsorLib.Hardness.GrochowQiao*` — the Grochow–Qiao path-algebra encoder,
  both directions, `grochowQiao_reducesToTI` (GI ≤ TI over `ℚ`) and its
  `SimpleGraph` form `grochowQiaoEncode_simpleGraph_iff`.

The project, Torsor, began as Orbcrypt, a symmetric encryption scheme (HGOE).
That scheme is broken and its code has been removed; see
`docs/CIPHER_RETROSPECTIVE.md`.
The roadmap is `docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`.
-/
