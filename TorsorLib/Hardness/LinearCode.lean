/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

/-!
# Linear codes and permutation code equivalence

A linear code of length indexed by a finite type `ι` over a field `F` is a
`Submodule F (ι → F)`. Two codes are *permutation equivalent* when some
coordinate permutation carries one onto the other. This is the code
equivalence problem of the cryptographic literature (LESS uses its monomial
variant), as opposed to the codeword-set equivalence of
`TorsorLib/Hardness/CodeEquivalence.lean`.

## Main definitions

* `TorsorLib.permCode π` — the linear map `x ↦ x ∘ π⁻¹` permuting coordinates.
* `TorsorLib.ArePermEquivalentLinear C₁ C₂` — `∃ π, C₁.map (permCode π) = C₂`.
* `TorsorLib.GIReducesToLinearCE F` — a many-one reduction from simple-graph
  isomorphism to permutation equivalence of linear codes over `F`.

## Main results

* `arePermEquivalentLinear_refl`, `_symm`, `_trans`.
* `support_permCode`: permuting coordinates permutes the support
  (`Function.support`), so it preserves Hamming weight.
* `arePermEquivalentLinear_reindex_iff`: equivalence is invariant under
  relabelling coordinates by a bijection `ι ≃ κ`.
-/

namespace TorsorLib

variable {F : Type*} [Field F] {ι κ : Type*}

/-- Permutation of coordinates as a linear map: `permCode π x = x ∘ π⁻¹`,
so the entry at coordinate `i` moves to coordinate `π i`. -/
def permCode (π : Equiv.Perm ι) : (ι → F) →ₗ[F] (ι → F) :=
  LinearMap.funLeft F F π.symm

/-- Coordinate `i` of `permCode π x` is coordinate `π⁻¹ i` of `x`. -/
@[simp] theorem permCode_apply (π : Equiv.Perm ι) (x : ι → F) (i : ι) :
    permCode π x i = x (π.symm i) := rfl

/-- `permCode` turns composition of permutations into composition of maps. -/
theorem permCode_mul (π₁ π₂ : Equiv.Perm ι) :
    (permCode (π₁ * π₂) : (ι → F) →ₗ[F] (ι → F)) = (permCode π₁).comp (permCode π₂) := by
  ext x i; simp [Equiv.Perm.mul_def]

/-- The identity permutation acts trivially. -/
theorem permCode_one : (permCode (1 : Equiv.Perm ι) : (ι → F) →ₗ[F] (ι → F)) = LinearMap.id := by
  ext x i; rfl

/-- Two linear codes are permutation equivalent when some coordinate
permutation maps the first onto the second. -/
def ArePermEquivalentLinear (C₁ C₂ : Submodule F (ι → F)) : Prop :=
  ∃ π : Equiv.Perm ι, C₁.map (permCode π) = C₂

/-- Every code is permutation equivalent to itself. -/
theorem arePermEquivalentLinear_refl (C : Submodule F (ι → F)) :
    ArePermEquivalentLinear C C :=
  ⟨1, by rw [permCode_one, Submodule.map_id]⟩

/-- Permutation equivalence is transitive. -/
theorem arePermEquivalentLinear_trans {C₁ C₂ C₃ : Submodule F (ι → F)}
    (h₁₂ : ArePermEquivalentLinear C₁ C₂) (h₂₃ : ArePermEquivalentLinear C₂ C₃) :
    ArePermEquivalentLinear C₁ C₃ := by
  obtain ⟨π₁, rfl⟩ := h₁₂
  obtain ⟨π₂, rfl⟩ := h₂₃
  exact ⟨π₂ * π₁, by rw [permCode_mul, Submodule.map_comp]⟩

/-- Permutation equivalence is symmetric. -/
theorem arePermEquivalentLinear_symm {C₁ C₂ : Submodule F (ι → F)}
    (h : ArePermEquivalentLinear C₁ C₂) : ArePermEquivalentLinear C₂ C₁ := by
  obtain ⟨π, rfl⟩ := h
  refine ⟨π⁻¹, ?_⟩
  rw [← Submodule.map_comp, ← permCode_mul, inv_mul_cancel, permCode_one, Submodule.map_id]

/-- Permuting coordinates permutes the support. -/
theorem support_permCode (π : Equiv.Perm ι) (x : ι → F) :
    Function.support (permCode π x) = π '' Function.support x := by
  ext i
  simp only [Function.mem_support, permCode_apply, ne_eq]
  constructor
  · intro h; exact ⟨π.symm i, h, by simp⟩
  · rintro ⟨j, hj, rfl⟩; simpa using hj

/-- Permuting coordinates preserves Hamming weight. -/
theorem ncard_support_permCode (π : Equiv.Perm ι) (x : ι → F) :
    (Function.support (permCode π x)).ncard = (Function.support x).ncard := by
  rw [support_permCode, Set.ncard_image_of_injective _ π.injective]

/-- Relabelling coordinates along a bijection `e : ι ≃ κ`:
`reindexCode e x = x ∘ e⁻¹`. -/
def reindexCode (e : ι ≃ κ) : (ι → F) →ₗ[F] (κ → F) :=
  LinearMap.funLeft F F e.symm

/-- Coordinate `k` of `reindexCode e x` is coordinate `e⁻¹ k` of `x`. -/
@[simp] theorem reindexCode_apply (e : ι ≃ κ) (x : ι → F) (k : κ) :
    reindexCode e x k = x (e.symm k) := rfl

/-- Relabelling there and back is the identity. -/
theorem reindexCode_symm_comp (e : ι ≃ κ) :
    (reindexCode e.symm).comp (reindexCode e) = (LinearMap.id : (ι → F) →ₗ[F] (ι → F)) := by
  ext x i; simp

/-- Conjugating a coordinate permutation by a relabelling. -/
theorem permCode_comp_reindexCode (e : ι ≃ κ) (π : Equiv.Perm ι) :
    (permCode (e.permCongr π)).comp (reindexCode e) =
      (reindexCode e).comp (permCode π : (ι → F) →ₗ[F] (ι → F)) := by
  ext x k
  show x (e.symm (e (π.symm (e.symm k)))) = x (π.symm (e.symm k))
  simp

/-- Permutation equivalence does not depend on how the coordinates are
labelled. -/
theorem arePermEquivalentLinear_reindex_iff (e : ι ≃ κ) (C₁ C₂ : Submodule F (ι → F)) :
    ArePermEquivalentLinear (C₁.map (reindexCode e)) (C₂.map (reindexCode e)) ↔
      ArePermEquivalentLinear C₁ C₂ := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨e.symm.permCongr π, ?_⟩
    have h := congrArg (Submodule.map (reindexCode e.symm)) hπ
    have hback : ∀ C : Submodule F (ι → F),
        (C.map (reindexCode e)).map (reindexCode e.symm) = C := fun C => by
      rw [← Submodule.map_comp, reindexCode_symm_comp, Submodule.map_id]
    rw [hback, ← Submodule.map_comp, ← Submodule.map_comp] at h
    rw [← h]
    congr 1
  · rintro ⟨π, rfl⟩
    exact ⟨e.permCongr π, by
      rw [← Submodule.map_comp, ← Submodule.map_comp, permCode_comp_reindexCode]⟩

/-- **Many-one reduction from simple-graph isomorphism to permutation
equivalence of linear codes over `F`.**

There exist a length function `dim` and an encoder from simple graphs on
`Fin m` to linear codes of length `dim m` over `F` such that two simple
graphs are isomorphic iff their codes are permutation equivalent.

The iff excludes constant encoders once non-isomorphic graphs exist. As
with the other reduction statements, the encoder's running time is not
formalised. -/
def GIReducesToLinearCE (F : Type*) [Field F] : Prop :=
  ∃ (dim : ℕ → ℕ) (encode : (m : ℕ) → SimpleGraph (Fin m) → Submodule F (Fin (dim m) → F)),
    ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔ ArePermEquivalentLinear (encode m G₁) (encode m G₂)

end TorsorLib
