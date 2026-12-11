/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import TorsorLib

/-!
# Headline statement freeze

Each `example` below restates a headline theorem and proves it by the
theorem itself. Propositions are written out in full, never through a named
`Prop` alias, so that weakening the alias also breaks this file. If a pull
request changes what a headline theorem claims, this file stops
compiling, and the edit to this file is where reviewers see the change of
claim. Run with
`lake env lean scripts/HeadlineStatements.lean` (CI does).

Every theorem listed here is **Proved** (no hypotheses beyond its
arguments), in the status vocabulary of `docs/API_SURFACE.md`.
-/

open TorsorLib

-- Petrank–Roth style encoder: forward direction, for arbitrary adjacency.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) :
    ArePermEquivalent (PetrankRoth.prEncode m adj₁) (PetrankRoth.prEncode m adj₂) :=
  PetrankRoth.prEncode_forward m adj₁ adj₂ h

-- Petrank–Roth style encoder: uniform code size.
example (m : ℕ) (adj : Fin m → Fin m → Bool) :
    (PetrankRoth.prEncode m adj).card = PetrankRoth.codeSizePR m :=
  PetrankRoth.prEncode_card m adj

-- Petrank–Roth: simple-graph isomorphism reduces to codeword-set
-- permutation equivalence (both directions).
example : ∃ (dim : ℕ → ℕ) (codeSize : ℕ → ℕ)
    (encode : (m : ℕ) → SimpleGraph (Fin m) → Finset (Fin (dim m) → Bool)),
    (∀ m, 0 < codeSize m) ∧
    (∀ m G, (encode m G).card = codeSize m) ∧
    (∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔ ArePermEquivalent (encode m G₁) (encode m G₂)) :=
  PetrankRoth.petrankRoth_reducesToCodewordSetEquiv

-- Petrank–Roth on simple graphs: isomorphism iff equivalent encodings.
example (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      ArePermEquivalent (PetrankRoth.prEncodeGraph m G₁) (PetrankRoth.prEncodeGraph m G₂) :=
  PetrankRoth.prEncodeGraph_iff G₁ G₂

-- Petrank–Roth on Boolean matrices: the reverse direction needs symmetric,
-- loopless matrices.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h₁ : PetrankRoth.IsSimpleAdj adj₁) (h₂ : PetrankRoth.IsSimpleAdj adj₂)
    (h : ArePermEquivalent (PetrankRoth.prEncode m adj₁) (PetrankRoth.prEncode m adj₂)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) :=
  PetrankRoth.prEncode_reverse h₁ h₂ h

-- Petrank–Roth: the encoder forgets self-loops, so no reverse direction
-- holds for directed graphs with loops.
example : ¬ ∀ adj₁ adj₂ : Fin 1 → Fin 1 → Bool,
    ArePermEquivalent (PetrankRoth.prEncode 1 adj₁) (PetrankRoth.prEncode 1 adj₂) →
      ∃ σ : Equiv.Perm (Fin 1), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) :=
  PetrankRoth.prEncode_not_faithful_on_loops

-- Grochow–Qiao encoder: forward direction at the GL³ level.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) :
    ∃ g : GL (Fin (GrochowQiao.dimGQ m)) ℚ × GL (Fin (GrochowQiao.dimGQ m)) ℚ ×
        GL (Fin (GrochowQiao.dimGQ m)) ℚ,
      g • GrochowQiao.grochowQiaoEncode m adj₁ = GrochowQiao.grochowQiaoEncode m adj₂ :=
  GrochowQiao.grochowQiaoEncode_forward m adj₁ adj₂ h

-- Grochow–Qiao encoder: non-zero on non-empty graphs.
example (m : ℕ) (h_m : 1 ≤ m) (adj : Fin m → Fin m → Bool) :
    GrochowQiao.grochowQiaoEncode m adj ≠ (fun _ _ _ => 0) :=
  GrochowQiao.grochowQiaoEncode_nonzero_of_pos_dim m h_m adj

-- Albert: an isotopy between unital associative algebras yields an algebra
-- isomorphism.
example {K A B : Type*} [CommSemiring K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (f g h : A ≃ₗ[K] B) (hiso : ∀ x y, f x * g y = h (x * y)) :
    Nonempty (A ≃ₐ[K] B) :=
  nonempty_algEquiv_of_isotopy hiso

-- GL³-isomorphic structure tensors give isomorphic algebras.
example {F A₁ A₂ : Type*} [Field F] [Ring A₁] [Ring A₂] [Algebra F A₁] [Algebra F A₂] {n : ℕ}
    (b₁ : Module.Basis (Fin n) F A₁) (b₂ : Module.Basis (Fin n) F A₂)
    (hT : ∃ g : GL (Fin n) F × GL (Fin n) F × GL (Fin n) F,
      g • (show Tensor3 n F from GrochowQiao.Manin.structureTensor b₁) =
        GrochowQiao.Manin.structureTensor b₂) :
    Nonempty (A₁ ≃ₐ[F] A₂) :=
  nonempty_algEquiv_of_areTensorIsomorphic b₁ b₂ hT

-- Grochow–Qiao reverse direction: a GL³ isomorphism of encodings gives a digraph isomorphism.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : ∃ g : GL (Fin (GrochowQiao.dimGQ m)) ℚ × GL (Fin (GrochowQiao.dimGQ m)) ℚ ×
        GL (Fin (GrochowQiao.dimGQ m)) ℚ,
      g • GrochowQiao.grochowQiaoEncode m adj₁ = GrochowQiao.grochowQiaoEncode m adj₂) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) :=
  GrochowQiao.grochowQiaoEncode_reverse m adj₁ adj₂ h

-- GI ≤ TI over ℚ, with no hypotheses.
example : ∃ (dim : ℕ → ℕ) (encode : (m : ℕ) → (Fin m → Fin m → Bool) → Tensor3 (dim m) ℚ),
    (∀ m, 1 ≤ m → ∀ adj, encode m adj ≠ (fun _ _ _ => 0)) ∧
    (∀ (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool),
      (∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) ↔
      ∃ g : GL (Fin (dim m)) ℚ × GL (Fin (dim m)) ℚ × GL (Fin (dim m)) ℚ,
        g • encode m adj₁ = encode m adj₂) :=
  GrochowQiao.grochowQiao_reducesToTI

-- GI ≤ TI for Mathlib simple graphs.
example (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      ∃ g : GL (Fin (GrochowQiao.dimGQ m)) ℚ × GL (Fin (GrochowQiao.dimGQ m)) ℚ ×
          GL (Fin (GrochowQiao.dimGQ m)) ℚ,
        g • GrochowQiao.grochowQiaoEncode m (adjBool G₁) =
          GrochowQiao.grochowQiaoEncode m (adjBool G₂) :=
  GrochowQiao.grochowQiaoEncode_simpleGraph_iff G₁ G₂

-- Codeword-set equivalence: the set of witnesses is a PAut coset.
example {n : ℕ} {F : Type*} [DecidableEq F] (C₁ C₂ : Finset (Fin n → F))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ c ∈ C₁, permuteCodeword σ c ∈ C₂)
    (hcard : C₁.card = C₂.card) :
    {ρ : Equiv.Perm (Fin n) | ∀ c ∈ C₁, permuteCodeword ρ c ∈ C₂}
      = {ρ : Equiv.Perm (Fin n) | ∃ τ ∈ PAut C₁, ρ = σ * τ} :=
  paut_equivalence_set_eq_coset C₁ C₂ σ hσ hcard

-- GI ≤ linear permutation code equivalence, over every field.
example (F : Type*) [Field F] (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      ∃ π : Equiv.Perm (GraphCode.Coord m),
        (GraphCode.code F G₁).map (LinearMap.funLeft F F π.symm) = GraphCode.code F G₂ :=
  GraphCode.code_iff G₁ G₂

example (F : Type*) [Field F] : ∃ (dim : ℕ → ℕ)
    (encode : (m : ℕ) → SimpleGraph (Fin m) → Submodule F (Fin (dim m) → F)),
    ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        ∃ π : Equiv.Perm (Fin (dim m)),
          (encode m G₁).map (LinearMap.funLeft F F π.symm) = encode m G₂ :=
  GraphCode.graphCode_reducesToLinearCE F

-- GI ≤ monomial code equivalence (the LESS problem), over every field.
example (F : Type*) [Field F] : ∃ (dim : ℕ → ℕ)
    (encode : (m : ℕ) → SimpleGraph (Fin m) → Submodule F (Fin (dim m) → F)),
    ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        ∃ (π : Equiv.Perm (Fin (dim m))) (d : Fin (dim m) → Fˣ),
          (encode m G₁).map (monoCode π d) = encode m G₂ :=
  GraphCode.graphCode_reducesToMonomialCE F

-- The monomial map in that statement, spelled out.
example {F : Type*} [Field F] {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n → Fˣ)
    (x : Fin n → F) (i : Fin n) : monoCode π d x i = (d i : F) * x (π.symm i) :=
  rfl
