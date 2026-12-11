/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import TorsorLib.Hardness.LinearCode
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The monomial group acting on generator matrices

LESS works with `k × n` generator matrices over a finite field `F`. Two
groups act on them:

* the monomial group `Monomial ι F` (a permutation `π` of the `n`
  coordinates with a unit scalar `d i` per coordinate) acts on every row by
  `TorsorLib.monoCode π d`;
* the general linear group `GL (Fin k) F` acts by left multiplication
  (Mathlib's action), which changes the basis of the row space.

The two actions commute (`smulCommClass_monomial_gl`). The row space of
`g • M` is the image of the row space of `M` under `monoCode` and the row
space of `A • M` is that of `M` (`rowSpace_monomial_smul`, `rowSpace_gl_smul`),
so a monomial element carrying `M₀` into the `GL`-orbit of `M₁` is a
monomial equivalence of the codes they generate
(`areMonomialEquivalentLinear_of_mem_orbit`).
-/

@[expose] public section

open TorsorLib

namespace LESS

/-- The monomial group on coordinates `ι`: a permutation of the coordinates
and a unit scalar for each. As a group it is the semidirect product
`(ι → Fˣ) ⋊ Perm ι`; `(π, d)` acts on vectors by `monoCode π d`. -/
def Monomial (ι F : Type) [Field F] : Type := Equiv.Perm ι × (ι → Fˣ)

variable {ι F : Type} [Field F]

namespace Monomial

/-- Build a monomial element from its permutation and scalars. -/
def mk (π : Equiv.Perm ι) (d : ι → Fˣ) : Monomial ι F := (π, d)

/-- The permutation part. -/
def perm (g : Monomial ι F) : Equiv.Perm ι := Prod.fst g

/-- The scalar part. -/
def scale (g : Monomial ι F) : ι → Fˣ := Prod.snd g

@[ext] theorem ext {g h : Monomial ι F} (hp : g.perm = h.perm) (hs : g.scale = h.scale) :
    g = h := Prod.ext hp hs

@[simp] theorem perm_mk (π : Equiv.Perm ι) (d : ι → Fˣ) : (mk π d : Monomial ι F).perm = π :=
  rfl

@[simp] theorem scale_mk (π : Equiv.Perm ι) (d : ι → Fˣ) : (mk π d : Monomial ι F).scale = d :=
  rfl

/-- Composition, matching `monoCode_comp`. -/
instance : Mul (Monomial ι F) :=
  ⟨fun g h => mk (g.perm * h.perm) fun i => g.scale i * h.scale (g.perm.symm i)⟩

instance : One (Monomial ι F) := ⟨mk 1 1⟩

/-- Inverse, matching `monoCode_inv_comp`. -/
instance : Inv (Monomial ι F) := ⟨fun g => mk g.perm⁻¹ fun i => (g.scale (g.perm i))⁻¹⟩

@[simp] theorem perm_mul (g h : Monomial ι F) : (g * h).perm = g.perm * h.perm := rfl

@[simp] theorem scale_mul (g h : Monomial ι F) (i : ι) :
    (g * h).scale i = g.scale i * h.scale (g.perm.symm i) := rfl

@[simp] theorem perm_one : (1 : Monomial ι F).perm = 1 := rfl

@[simp] theorem scale_one (i : ι) : (1 : Monomial ι F).scale i = 1 := rfl

@[simp] theorem perm_inv (g : Monomial ι F) : g⁻¹.perm = g.perm⁻¹ := rfl

@[simp] theorem scale_inv (g : Monomial ι F) (i : ι) : g⁻¹.scale i = (g.scale (g.perm i))⁻¹ :=
  rfl

instance : Group (Monomial ι F) where
  mul_assoc a b c := by
    ext i
    · simp [mul_assoc]
    · simp [mul_assoc, Equiv.Perm.mul_def]
  one_mul a := by
    ext i
    · simp
    · simp only [scale_mul, perm_one, scale_one, one_mul]; rfl
  mul_one a := by ext i <;> simp
  inv_mul_cancel a := by
    ext i
    · simp
    · simp only [scale_mul, scale_inv, perm_inv, scale_one]
      have h : (a.perm⁻¹).symm i = a.perm i := rfl
      rw [h, inv_mul_cancel]

instance [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] :
    Fintype (Monomial ι F) :=
  inferInstanceAs (Fintype (Equiv.Perm ι × (ι → Fˣ)))

end Monomial

/-! ## The two actions on generator matrices -/

variable {κ : Type}

/-- The monomial group acts on every row of a generator matrix. -/
instance : SMul (Monomial ι F) (Matrix κ ι F) :=
  ⟨fun g M => Matrix.of fun r => monoCode g.perm g.scale (M r)⟩

/-- Entry `(r, i)` of `g • M` is `d i * M r (π⁻¹ i)`. -/
@[simp] theorem monomial_smul_apply (g : Monomial ι F) (M : Matrix κ ι F) (r : κ) (i : ι) :
    (g • M) r i = (g.scale i : F) * M r (g.perm.symm i) := rfl

instance : MulAction (Monomial ι F) (Matrix κ ι F) where
  one_smul M := by
    ext r i
    simp only [monomial_smul_apply, Monomial.perm_one, Monomial.scale_one, Units.val_one, one_mul]
    rfl
  mul_smul g h M := by
    ext r i
    simp [Equiv.Perm.mul_def, mul_assoc]

/-- The monomial action on columns commutes with the action of `GL κ F` on
rows. -/
instance smulCommClass_monomial_gl [Fintype κ] [DecidableEq κ] :
    SMulCommClass (Monomial ι F) (GL κ F) (Matrix κ ι F) where
  smul_comm g A M := by
    ext r i
    simp only [Matrix.GeneralLinearGroup.smul_def, monomial_smul_apply, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The code generated by a matrix: the span of its rows. -/
def rowSpace (M : Matrix κ ι F) : Submodule F (ι → F) := Submodule.span F (Set.range M)

/-- The row space of `g • M` is the image of the row space of `M` under the
monomial map of `g`. -/
theorem rowSpace_monomial_smul (g : Monomial ι F) (M : Matrix κ ι F) :
    rowSpace (g • M) = (rowSpace M).map (monoCode g.perm g.scale) := by
  rw [rowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨M r, ⟨r, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, rfl⟩

/-- Row `r` of `B * M` is the combination of the rows of `M` with
coefficients `B r`. -/
theorem mul_row_eq_sum [Fintype κ] (B : Matrix κ κ F) (M : Matrix κ ι F) (r : κ) :
    (B * M) r = ∑ j, B r j • M j := by
  ext i
  simp [Matrix.mul_apply, Finset.sum_apply]

/-- The rows of `B * M` are combinations of the rows of `M`. -/
theorem rowSpace_mul_le [Fintype κ] (B : Matrix κ κ F) (M : Matrix κ ι F) :
    rowSpace (B * M) ≤ rowSpace M := by
  rw [rowSpace, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  rw [mul_row_eq_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A change of basis does not change the code. -/
theorem rowSpace_gl_smul [Fintype κ] [DecidableEq κ] (A : GL κ F) (M : Matrix κ ι F) :
    rowSpace (A • M) = rowSpace M := by
  refine le_antisymm (rowSpace_mul_le _ M) ?_
  have hM : M = ((A⁻¹ : GL κ F) : Matrix κ κ F) * (A • M) := by
    rw [Matrix.GeneralLinearGroup.smul_def, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  conv_lhs => rw [hM]
  exact rowSpace_mul_le _ _

/-- If `g • M₀` is a change of basis of `M₁`, the codes generated by `M₀` and
`M₁` are monomially equivalent. -/
theorem areMonomialEquivalentLinear_of_mem_orbit [Fintype κ] [DecidableEq κ]
    {M₀ M₁ : Matrix κ ι F} {g : Monomial ι F}
    (h : g • M₀ ∈ MulAction.orbit (GL κ F) M₁) :
    AreMonomialEquivalentLinear (rowSpace M₀) (rowSpace M₁) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨g.perm, g.scale, ?_⟩
  rw [← rowSpace_monomial_smul, ← hA, rowSpace_gl_smul]


/-! ## Bases of the same code differ by a change of basis -/

/-- If every row of `N` lies in the code of `M`, then `N = C * M` for some
square matrix `C`. -/
theorem exists_mul_eq_of_rowSpace_le [Fintype κ] {M N : Matrix κ ι F}
    (h : rowSpace N ≤ rowSpace M) : ∃ C : Matrix κ κ F, C * M = N := by
  have hrow : ∀ r, ∃ c : κ → F, ∑ j, c j • M j = N r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun F).mp (h (Submodule.subset_span ⟨r, rfl⟩))
  choose c hc using hrow
  refine ⟨Matrix.of c, ?_⟩
  ext r i
  rw [mul_row_eq_sum, ← hc r]
  rfl

/-- With linearly independent rows, `B * M = M` forces `B = 1`. -/
theorem eq_one_of_mul_eq_self [Fintype κ] [DecidableEq κ] {M : Matrix κ ι F}
    (hM : LinearIndependent F M) {B : Matrix κ κ F} (h : B * M = M) : B = 1 := by
  ext r j
  have hzero : ∑ l, (B r l - (1 : Matrix κ κ F) r l) • M l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← mul_row_eq_sum, h, Matrix.one_mul, sub_self]
  have := Fintype.linearIndependent_iff.mp hM _ hzero j
  exact sub_eq_zero.mp this

/-- Two matrices with linearly independent rows and the same code differ by
a change of basis. -/
theorem exists_gl_smul_eq_of_rowSpace_eq [Fintype κ] [DecidableEq κ] {M N : Matrix κ ι F}
    (hM : LinearIndependent F M) (hN : LinearIndependent F N) (h : rowSpace N = rowSpace M) :
    ∃ A : GL κ F, A • M = N := by
  obtain ⟨C, hC⟩ := exists_mul_eq_of_rowSpace_le h.le
  obtain ⟨D, hD⟩ := exists_mul_eq_of_rowSpace_le h.ge
  have hDC : D * C = 1 := eq_one_of_mul_eq_self hM (by rw [Matrix.mul_assoc, hC, hD])
  have hCD : C * D = 1 := eq_one_of_mul_eq_self hN (by rw [Matrix.mul_assoc, hD, hC])
  exact ⟨⟨C, D, hCD, hDC⟩, hC⟩


/-! ## Monomial maps are linear automorphisms -/

/-- The monomial map of `g` as a linear automorphism of `ι → F`. -/
def Monomial.toLinearEquiv (g : Monomial ι F) : (ι → F) ≃ₗ[F] (ι → F) :=
  LinearEquiv.ofLinearMap (monoCode g.perm g.scale) (monoCode g⁻¹.perm g⁻¹.scale)
    (by
      have h : ∀ j, (g.perm⁻¹ : Equiv.Perm ι).symm j = g.perm j := fun _ => rfl
      ext x i
      simp [Monomial.scale_inv, Monomial.perm_inv, h])
    (by
      ext x i
      simp only [LinearMap.comp_apply, monoCode_apply, Monomial.scale_inv, Monomial.perm_inv,
        LinearMap.id_coe, id_eq]
      have h : (g.perm⁻¹ : Equiv.Perm ι).symm i = g.perm i := rfl
      rw [h, Equiv.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul])

/-! ## Full-rank generator matrices -/

/-- `k × n` generator matrices whose rows are a basis of the code they span
(the row space has dimension `k`). Both actions preserve them. -/
abbrev FullRank (F : Type) [Field F] (k n : ℕ) : Type :=
  {M : Matrix (Fin k) (Fin n) F // Module.finrank F (rowSpace M) = k}

namespace FullRank

variable {k n : ℕ}

instance : SMul (Monomial (Fin n) F) (FullRank F k n) :=
  ⟨fun g M => ⟨g • M.1, by
    rw [rowSpace_monomial_smul]
    exact (LinearEquiv.finrank_map_eq (Monomial.toLinearEquiv g) _).trans M.2⟩⟩

instance : SMul (GL (Fin k) F) (FullRank F k n) :=
  ⟨fun A M => ⟨A • M.1, by rw [rowSpace_gl_smul]; exact M.2⟩⟩

@[simp] theorem val_monomial_smul (g : Monomial (Fin n) F) (M : FullRank F k n) :
    (g • M).1 = g • M.1 := rfl

@[simp] theorem val_gl_smul (A : GL (Fin k) F) (M : FullRank F k n) :
    (A • M).1 = A • M.1 := rfl

instance : MulAction (Monomial (Fin n) F) (FullRank F k n) where
  one_smul M := Subtype.ext (one_smul _ M.1)
  mul_smul g h M := Subtype.ext (mul_smul g h M.1)

instance : MulAction (GL (Fin k) F) (FullRank F k n) where
  one_smul M := Subtype.ext (one_smul _ M.1)
  mul_smul A B M := Subtype.ext (mul_smul A B M.1)

instance : SMulCommClass (Monomial (Fin n) F) (GL (Fin k) F) (FullRank F k n) where
  smul_comm g A M := Subtype.ext (smul_comm g A M.1)

/-- A monomial element carrying `M₀` into the change-of-basis orbit of `M₁`
is a monomial equivalence of the codes they generate. -/
theorem areMonomialEquivalentLinear_of_mem_orbit {M₀ M₁ : FullRank F k n}
    {g : Monomial (Fin n) F} (h : g • M₀ ∈ MulAction.orbit (GL (Fin k) F) M₁) :
    AreMonomialEquivalentLinear (rowSpace M₀.1) (rowSpace M₁.1) := by
  obtain ⟨A, hA⟩ := h
  exact LESS.areMonomialEquivalentLinear_of_mem_orbit ⟨A, congrArg Subtype.val hA⟩

/-- The rows of a full-rank generator matrix are linearly independent. -/
theorem linearIndependent (M : FullRank F k n) : LinearIndependent F M.1 :=
  linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Fintype.card_fin]
    exact M.2.symm)

/-- **Converse.** Monomially equivalent codes with full-rank generator
matrices give a monomial element carrying `M₀` into the change-of-basis orbit
of `M₁`. -/
theorem exists_mem_orbit_of_areMonomialEquivalentLinear {M₀ M₁ : FullRank F k n}
    (h : AreMonomialEquivalentLinear (rowSpace M₀.1) (rowSpace M₁.1)) :
    ∃ g : Monomial (Fin n) F, g • M₀ ∈ MulAction.orbit (GL (Fin k) F) M₁ := by
  obtain ⟨π, d, hmap⟩ := h
  refine ⟨Monomial.mk π d, ?_⟩
  have hspan : rowSpace (Monomial.mk π d • M₀).1 = rowSpace M₁.1 := by
    rw [val_monomial_smul, rowSpace_monomial_smul]
    exact hmap
  obtain ⟨A, hA⟩ := exists_gl_smul_eq_of_rowSpace_eq (linearIndependent M₁)
    (linearIndependent (Monomial.mk π d • M₀)) hspan
  exact ⟨A, Subtype.ext hA⟩

end FullRank

end LESS
