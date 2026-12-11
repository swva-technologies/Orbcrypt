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
public import Orbcrypt.Hardness.CodeEquivalence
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
public import Orbcrypt.Hardness.GrochowQiao.WedderburnMalcev
public import Orbcrypt.Hardness.GrochowQiao.StructureTensor
public import Orbcrypt.Hardness.GrochowQiao.Forward
public import Orbcrypt.Hardness.GrochowQiao.PermMatrix
public import Orbcrypt.Hardness.GrochowQiao.Reverse
public import Orbcrypt.Hardness.GrochowQiao.TensorUnfold
public import Orbcrypt.Hardness.GrochowQiao.RankInvariance
public import Orbcrypt.Hardness.GrochowQiao.SlotSignature
public import Orbcrypt.Hardness.GrochowQiao.EncoderSlabEval
public import Orbcrypt.Hardness.GrochowQiao.PathBlockSubspace
public import Orbcrypt.Hardness.GrochowQiao.SlotBijection
public import Orbcrypt.Hardness.GrochowQiao.VertexPermDescent
public import Orbcrypt.Hardness.GrochowQiao.BlockDecomp
public import Orbcrypt.Hardness.GrochowQiao.AlgEquivLift
public import Orbcrypt.Hardness.GrochowQiao.WMSigmaExtraction
public import Orbcrypt.Hardness.GrochowQiao.AdjacencyInvariance
public import Orbcrypt.Hardness.GrochowQiao.Rigidity
public import Orbcrypt.Hardness.GrochowQiao.EncoderPolynomialIdentities
public import Orbcrypt.Hardness.GrochowQiao.TensorIdentityPreservation
public import Orbcrypt.Hardness.GrochowQiao.PathOnlyTensor
public import Orbcrypt.Hardness.GrochowQiao.AlgEquivFromGL3
public import Orbcrypt.Hardness.GrochowQiao.EncoderUnitCompatibility
public import Orbcrypt.Hardness.GrochowQiao.Manin.StructureTensor
public import Orbcrypt.Hardness.GrochowQiao.Manin.BasisChange
public import Orbcrypt.Hardness.GrochowQiao.Manin.TensorStabilizer
public import Orbcrypt.Hardness.GrochowQiao.PaddingInvariant
public import Orbcrypt.Hardness.GrochowQiao.PathOnlyAlgebra
public import Orbcrypt.Hardness.GrochowQiao.Discharge
public import Orbcrypt.Hardness.GrochowQiao.PathOnlyAlgEquivSigma
public import Orbcrypt.Hardness.GrochowQiao.EncoderAlgebra
public import Orbcrypt.Hardness.GrochowQiao

/-!
# Orbcrypt

Root import file. The library contains:

* `Orbcrypt.GroupAction.*` — orbits, stabilisers, canonical forms and
  invariants for finite group actions (reused by the planned group-action
  signature library).
* `Orbcrypt.Hardness.CodeEquivalence`, `Orbcrypt.Hardness.TensorAction` —
  codeword-set permutation equivalence, the `GL³` action on 3-tensors, and
  the statements of the reductions from graph isomorphism.
* `Orbcrypt.Hardness.PetrankRoth*` — the Petrank–Roth style encoder, both
  directions for simple graphs, and `petrankRoth_reducesToCodewordSetEquiv`.
* `Orbcrypt.Hardness.Isotopy`, `Orbcrypt.Hardness.TensorIsotopy`,
  `Orbcrypt.Hardness.SquareZeroSplitting` — tensor isomorphism of structure
  tensors gives an algebra isomorphism, and algebra isomorphisms of
  radical-square-zero algebras preserve the quiver.
* `Orbcrypt.Hardness.GrochowQiao*` — the Grochow–Qiao path-algebra encoder,
  both directions, and `grochowQiao_reducesToTI` (GI ≤ TI over `ℚ`).

Orbcrypt was originally a symmetric encryption scheme (HGOE). That scheme is
broken and its code has been removed; see `docs/CIPHER_RETROSPECTIVE.md`.
The roadmap is `docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`.
-/
