/-
  Orbcrypt  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import Orbcrypt.GroupAction.Basic
import Orbcrypt.GroupAction.Canonical
import Orbcrypt.GroupAction.CanonicalLexMin
import Orbcrypt.GroupAction.Invariant
import Orbcrypt.Hardness.CodeEquivalence
import Orbcrypt.Hardness.TensorAction
import Orbcrypt.Hardness.Isotopy
import Orbcrypt.Hardness.TensorIsotopy
import Orbcrypt.Hardness.PetrankRoth.BitLayout
import Orbcrypt.Hardness.PetrankRoth
import Orbcrypt.Hardness.PetrankRoth.MarkerForcing
import Orbcrypt.Hardness.PetrankRoth.Reverse
import Orbcrypt.Hardness.GrochowQiao.PathAlgebra
import Orbcrypt.Hardness.GrochowQiao.AlgebraWrapper
import Orbcrypt.Hardness.GrochowQiao.WedderburnMalcev
import Orbcrypt.Hardness.GrochowQiao.StructureTensor
import Orbcrypt.Hardness.GrochowQiao.Forward
import Orbcrypt.Hardness.GrochowQiao.PermMatrix
import Orbcrypt.Hardness.GrochowQiao.Reverse
import Orbcrypt.Hardness.GrochowQiao.TensorUnfold
import Orbcrypt.Hardness.GrochowQiao.RankInvariance
import Orbcrypt.Hardness.GrochowQiao.SlotSignature
import Orbcrypt.Hardness.GrochowQiao.EncoderSlabEval
import Orbcrypt.Hardness.GrochowQiao.PathBlockSubspace
import Orbcrypt.Hardness.GrochowQiao.SlotBijection
import Orbcrypt.Hardness.GrochowQiao.VertexPermDescent
import Orbcrypt.Hardness.GrochowQiao.BlockDecomp
import Orbcrypt.Hardness.GrochowQiao.AlgEquivLift
import Orbcrypt.Hardness.GrochowQiao.WMSigmaExtraction
import Orbcrypt.Hardness.GrochowQiao.AdjacencyInvariance
import Orbcrypt.Hardness.GrochowQiao.Rigidity
import Orbcrypt.Hardness.GrochowQiao.EncoderPolynomialIdentities
import Orbcrypt.Hardness.GrochowQiao.TensorIdentityPreservation
import Orbcrypt.Hardness.GrochowQiao.PathOnlyTensor
import Orbcrypt.Hardness.GrochowQiao.AlgEquivFromGL3
import Orbcrypt.Hardness.GrochowQiao.EncoderUnitCompatibility
import Orbcrypt.Hardness.GrochowQiao.Manin.StructureTensor
import Orbcrypt.Hardness.GrochowQiao.Manin.BasisChange
import Orbcrypt.Hardness.GrochowQiao.Manin.TensorStabilizer
import Orbcrypt.Hardness.GrochowQiao.PaddingInvariant
import Orbcrypt.Hardness.GrochowQiao.PathOnlyAlgebra
import Orbcrypt.Hardness.GrochowQiao.Discharge
import Orbcrypt.Hardness.GrochowQiao.PathOnlyAlgEquivSigma
import Orbcrypt.Hardness.GrochowQiao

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
* `Orbcrypt.Hardness.GrochowQiao*` — the Grochow–Qiao path-algebra encoder,
  its forward direction at the `GL³` level, and the reverse-direction
  infrastructure (conditional on `GrochowQiaoRigidity`).

Orbcrypt was originally a symmetric encryption scheme (HGOE). That scheme is
broken and its code has been removed; see `docs/CIPHER_RETROSPECTIVE.md`.
The roadmap is `docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`.
-/
