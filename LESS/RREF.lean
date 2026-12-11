/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import LESS.Monomial
public import TorsorLib.GroupAction.Canonical
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Reduced row echelon form

LESS commits to a code through the reduced row echelon form (RREF) of a
generator matrix. This file proves that the RREF is a canonical form for the
change-of-basis action of `GL k F` on full-rank `k × n` generator matrices.

A matrix `R` is in RREF with pivot columns `p : Fin k → Fin n`
(`IsRREFWith R p`) when `p` is strictly increasing, column `p j` of `R` is the
`j`-th unit vector, and row `i` vanishes before column `p i`.

## Main results

* `IsRREFWith.leadSet_rowSpace` — the pivot columns are exactly the leading
  columns of the nonzero vectors of the code, so they depend only on the code.
* `IsRREFWith.eq_of_rowSpace_eq` — **uniqueness**: two matrices in RREF with
  the same row space are equal.
* `exists_isRREFWith_rowSpace_eq` — **existence**: every full-rank code has a
  generator matrix in RREF.
* `rrefCanonicalForm` — the RREF as a `CanonicalForm (GL (Fin k) F)
  (FullRank F k n)`; `rrefCanonicalForm_isRREF` says its output is in RREF.
  It is defined by choice from existence; uniqueness makes any algorithm that
  outputs a matrix in RREF with the same row space agree with it.
  `LESS.Gauss` gives one: Gauss–Jordan elimination.
-/

@[expose] public section

namespace LESS

variable {F : Type} [Field F] {k n : ℕ}

/-! ## Leading columns -/

/-- Column `c` is the leading column of `v`: `v c ≠ 0` and `v` vanishes
before `c`. -/
def IsLead (v : Fin n → F) (c : Fin n) : Prop := v c ≠ 0 ∧ ∀ d, d < c → v d = 0

/-- A vector has at most one leading column. -/
theorem IsLead.unique {v : Fin n → F} {c d : Fin n} (hc : IsLead v c) (hd : IsLead v d) :
    c = d := by
  rcases lt_trichotomy c d with h | h | h
  · exact absurd (hd.2 c h) hc.1
  · exact h
  · exact absurd (hc.2 d h) hd.1

/-- A nonzero vector has a leading column. -/
theorem exists_isLead {v : Fin n → F} (hv : v ≠ 0) : ∃ c, IsLead v c := by
  classical
  have hne : (Finset.univ.filter fun c => v c ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hv (funext fun c => by simpa using h (Finset.mem_univ c))
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ id hne
  refine ⟨c, (Finset.mem_filter.mp hc).2, fun d hd => ?_⟩
  by_contra hvd
  exact absurd (hmin d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hvd⟩)) (not_le.mpr hd)

/-- The leading columns of the vectors of a code. -/
def leadSet (V : Submodule F (Fin n → F)) : Set (Fin n) := {c | ∃ v ∈ V, IsLead v c}

/-! ## Reduced row echelon form -/

/-- `R` is in reduced row echelon form with pivot columns `p`. -/
structure IsRREFWith (R : Matrix (Fin k) (Fin n) F) (p : Fin k → Fin n) : Prop where
  /-- The pivot columns increase. -/
  strictMono : StrictMono p
  /-- Column `p j` is the `j`-th unit vector. -/
  pivot : ∀ i j, R i (p j) = if i = j then 1 else 0
  /-- Row `i` vanishes before its pivot. -/
  zero_of_lt : ∀ i c, c < p i → R i c = 0

/-- `R` is in reduced row echelon form. -/
def IsRREF (R : Matrix (Fin k) (Fin n) F) : Prop := ∃ p, IsRREFWith R p

namespace IsRREFWith

variable {R : Matrix (Fin k) (Fin n) F} {p : Fin k → Fin n}

/-- A vector of the code of `R` is the combination of the rows of `R` with
its own entries at the pivot columns as coefficients. -/
theorem eq_sum_of_mem (hR : IsRREFWith R p) {v : Fin n → F} (hv : v ∈ rowSpace R) :
    v = ∑ i, v (p i) • R i := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  have hcoef : ∀ j, (∑ i, a i • R i) (p j) = a j := by
    intro j
    simp [Finset.sum_apply, hR.pivot]
  simp only [hcoef]

/-- Row `i` leads at its pivot. -/
theorem isLead_row (hR : IsRREFWith R p) (i : Fin k) : IsLead (R i) (p i) :=
  ⟨by simp [hR.pivot], hR.zero_of_lt i⟩

/-- The pivot columns are the leading columns of the code. -/
theorem leadSet_rowSpace (hR : IsRREFWith R p) : leadSet (rowSpace R) = Set.range p := by
  classical
  ext c
  constructor
  · rintro ⟨v, hv, hlead⟩
    have hsum := hR.eq_sum_of_mem hv
    have hne : (Finset.univ.filter fun i => v (p i) ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      apply hlead.1
      rw [hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ => by
        simp [show v (p i) = 0 by simpa using h (Finset.mem_univ i)]
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ id hne
    have hi₀' : v (p i₀) ≠ 0 := (Finset.mem_filter.mp hi₀).2
    refine ⟨i₀, ?_⟩
    rcases lt_trichotomy (p i₀) c with h | h | h
    · exact absurd (hlead.2 _ h) hi₀'
    · exact h
    · exfalso
      apply hlead.1
      rw [hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hvi : v (p i) = 0
      · simp [hvi]
      · have hle : i₀ ≤ i := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
        rw [hR.zero_of_lt i c (lt_of_lt_of_le h (hR.strictMono.monotone hle)), mul_zero]
  · rintro ⟨i, rfl⟩
    exact ⟨R i, Submodule.subset_span ⟨i, rfl⟩, hR.isLead_row i⟩

/-- **Uniqueness of the RREF.** Two matrices in reduced row echelon form with
the same row space are equal. -/
theorem eq_of_rowSpace_eq {R' : Matrix (Fin k) (Fin n) F} {p' : Fin k → Fin n}
    (hR : IsRREFWith R p) (hR' : IsRREFWith R' p') (h : rowSpace R = rowSpace R') :
    R = R' := by
  have hp : p = p' := Set.range_injOn_strictMono_of_wellFoundedLT hR.strictMono hR'.strictMono
    (by rw [← hR.leadSet_rowSpace, ← hR'.leadSet_rowSpace, h])
  subst hp
  funext i
  have hmem : R' i ∈ rowSpace R := h ▸ Submodule.subset_span ⟨i, rfl⟩
  rw [hR.eq_sum_of_mem hmem]
  simp only [hR'.pivot, ite_smul, one_smul, zero_smul]
  refine (Finset.sum_eq_single i (fun j _ hji => ite_eq_right (Ne.symm hji))
    (fun h => absurd (Finset.mem_univ i) h)).trans (ite_eq_left rfl) |>.symm

end IsRREFWith

/-! ## Existence -/

/-- Vectors with pairwise distinct leading columns are linearly independent. -/
theorem linearIndependent_of_isLead {ι : Type} [Fintype ι] {v : ι → Fin n → F}
    {c : ι → Fin n} (hc : Function.Injective c) (hl : ∀ i, IsLead (v i) (c i)) :
    LinearIndependent F v := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  by_contra hne
  push Not at hne
  have hS : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ c hS
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  have heval := congrFun hg (c i₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single i₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i₀) h)]
    at heval
  · exact mul_ne_zero hgi₀ (hl i₀).1 heval
  · by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩)
      have hlt : c i₀ < c j := lt_of_le_of_ne hle fun h => hj (hc h.symm)
      rw [(hl j).2 _ hlt, mul_zero]

section existence

variable (V : Submodule F (Fin n → F))

/-- The leading columns of a code, as a finite set. -/
noncomputable def leadFinset : Finset (Fin n) := (Set.toFinite (leadSet V)).toFinset

/-- Membership in `leadFinset V` is membership in `leadSet V`. -/
theorem mem_leadFinset {c : Fin n} : c ∈ leadFinset V ↔ c ∈ leadSet V :=
  Set.Finite.mem_toFinset _

/-- Restriction of the code to its leading columns. -/
noncomputable def leadRestrict : V →ₗ[F] (leadFinset V → F) :=
  (LinearMap.funLeft F F (Subtype.val : leadFinset V → Fin n)).comp V.subtype

/-- `leadRestrict V v` reads `v` at the leading columns. -/
@[simp] theorem leadRestrict_apply (v : V) (c : leadFinset V) :
    leadRestrict V v c = (v : Fin n → F) c := rfl

/-- A vector of the code that vanishes on the leading columns is zero. -/
theorem leadRestrict_injective : Function.Injective (leadRestrict V) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  by_contra hne
  have hne' : (v : Fin n → F) ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨c, hc⟩ := exists_isLead hne'
  have hmem : c ∈ leadFinset V := (mem_leadFinset V).mpr ⟨v, v.2, hc⟩
  exact hc.1 (by simpa using congrFun hv ⟨c, hmem⟩)

/-- The code has dimension at most the number of its leading columns, since
restriction to them is injective. -/
theorem finrank_le_card_leadFinset : Module.finrank F V ≤ (leadFinset V).card := by
  have := LinearMap.finrank_le_finrank_of_injective (leadRestrict_injective V)
  simpa [Module.finrank_fintype_fun_eq_card] using this

/-- The number of leading columns is at most the dimension: vectors with
distinct leading columns are linearly independent. -/
theorem card_leadFinset_le_finrank : (leadFinset V).card ≤ Module.finrank F V := by
  have hex : ∀ c : leadFinset V, ∃ v : V, IsLead (v : Fin n → F) c := fun c => by
    obtain ⟨v, hv, hl⟩ := (mem_leadFinset V).mp c.2
    exact ⟨⟨v, hv⟩, hl⟩
  choose u hu using hex
  have hli : LinearIndependent F u :=
    LinearIndependent.of_comp V.subtype
      (linearIndependent_of_isLead (c := fun c : leadFinset V => (c : Fin n))
        Subtype.val_injective hu)
  simpa using hli.fintype_card_le_finrank

/-- A code has exactly as many leading columns as its dimension. -/
theorem card_leadFinset : (leadFinset V).card = Module.finrank F V :=
  le_antisymm (card_leadFinset_le_finrank V) (finrank_le_card_leadFinset V)

/-- **Existence of the RREF.** Every code of dimension `k` has a `k`-row
generator matrix in reduced row echelon form. Its pivots are the leading
columns of the code, and row `i` is the code vector that is `1` at the
`i`-th leading column and `0` at the others. -/
theorem exists_isRREFWith_rowSpace_eq (hV : Module.finrank F V = k) :
    ∃ R : Matrix (Fin k) (Fin n) F, ∃ p, IsRREFWith R p ∧ rowSpace R = V := by
  classical
  have hcard : (leadFinset V).card = k := (card_leadFinset V).trans hV
  have hsurj : Function.Surjective (leadRestrict V) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_leadFinset])).mp
      (leadRestrict_injective V)
  let e := LinearEquiv.ofBijective (leadRestrict V) ⟨leadRestrict_injective V, hsurj⟩
  let p : Fin k → Fin n := fun i => (leadFinset V).orderEmbOfFin hcard i
  have hpmem : ∀ i, p i ∈ leadFinset V := fun i => Finset.orderEmbOfFin_mem _ hcard i
  have hpmono : StrictMono p := ((leadFinset V).orderEmbOfFin hcard).strictMono
  let R : Matrix (Fin k) (Fin n) F := fun i =>
    (e.symm (fun c => if (c : Fin n) = p i then 1 else 0) : V)
  have hRV : ∀ i, R i ∈ V := fun i => (e.symm _).2
  have hRL : ∀ i (c : leadFinset V), R i c = if (c : Fin n) = p i then 1 else 0 := by
    intro i c
    have := congrFun (e.apply_symm_apply (fun c : leadFinset V =>
      if (c : Fin n) = p i then (1 : F) else 0)) c
    exact this
  have hpivot : ∀ i j, R i (p j) = if i = j then 1 else 0 := by
    intro i j
    rw [hRL i ⟨p j, hpmem j⟩]
    simp only [hpmono.injective.eq_iff, eq_comm]
  have hzero : ∀ i c, c < p i → R i c = 0 := by
    intro i c hc
    by_contra hne
    have hRi : R i ≠ 0 := fun h => hne (by rw [h, Pi.zero_apply])
    obtain ⟨l, hl⟩ := exists_isLead hRi
    have hlc : l ≤ c := by
      by_contra h
      exact hne (hl.2 c (lt_of_not_ge h))
    have hlmem : l ∈ leadFinset V := (mem_leadFinset V).mpr ⟨R i, hRV i, hl⟩
    have hlr : l ∈ Set.range ((leadFinset V).orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact hlmem
    obtain ⟨j, hj⟩ := hlr
    have hRij := hl.1
    rw [← hj] at hRij
    change R i (p j) ≠ 0 at hRij
    rw [hpivot] at hRij
    have hij : i = j := by by_contra h; exact hRij (by simp [h])
    subst hij
    exact (not_le.mpr hc) (hj.le.trans hlc)
  have hR : IsRREFWith R p := ⟨hpmono, hpivot, hzero⟩
  refine ⟨R, p, hR, ?_⟩
  have hle : rowSpace R ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hRV i)
  have hli : LinearIndependent F R := linearIndependent_of_isLead hpmono.injective hR.isLead_row
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [hV, rowSpace, finrank_span_eq_card hli, Fintype.card_fin]

end existence

/-! ## The RREF as a canonical form -/

/-- Every full-rank generator matrix has an RREF generator matrix of the same
code. -/
theorem exists_isRREF_rowSpace_eq (M : FullRank F k n) :
    ∃ R : Matrix (Fin k) (Fin n) F, IsRREF R ∧ rowSpace R = rowSpace M.1 := by
  obtain ⟨R, p, hR, hV⟩ := exists_isRREFWith_rowSpace_eq (rowSpace M.1) M.2
  exact ⟨R, ⟨p, hR⟩, hV⟩

/-- The reduced row echelon form of a full-rank generator matrix: the unique
matrix in RREF with the same row space. -/
noncomputable def rref (M : FullRank F k n) : FullRank F k n :=
  ⟨Classical.choose (exists_isRREF_rowSpace_eq M), by
    rw [(Classical.choose_spec (exists_isRREF_rowSpace_eq M)).2]
    exact M.2⟩

/-- `rref M` is in reduced row echelon form. -/
theorem isRREF_rref (M : FullRank F k n) : IsRREF (rref M).1 :=
  (Classical.choose_spec (exists_isRREF_rowSpace_eq M)).1

/-- `rref M` generates the same code as `M`. -/
theorem rowSpace_rref (M : FullRank F k n) : rowSpace (rref M).1 = rowSpace M.1 :=
  (Classical.choose_spec (exists_isRREF_rowSpace_eq M)).2

/-- Any matrix in RREF generating the code of `M` is `rref M`: an algorithm
that outputs one (Gaussian elimination) computes `rref`. -/
theorem rref_eq_of_isRREF (M : FullRank F k n) {R : Matrix (Fin k) (Fin n) F}
    (hR : IsRREF R) (h : rowSpace R = rowSpace M.1) : (rref M).1 = R := by
  obtain ⟨p, hp⟩ := isRREF_rref M
  obtain ⟨p', hp'⟩ := hR
  exact hp.eq_of_rowSpace_eq hp' ((rowSpace_rref M).trans h.symm)

/-- Two full-rank generator matrices with the same code differ by `GL k`. -/
theorem FullRank.mem_orbit_of_rowSpace_eq {M N : FullRank F k n}
    (h : rowSpace M.1 = rowSpace N.1) : M ∈ MulAction.orbit (GL (Fin k) F) N := by
  obtain ⟨A, hA⟩ := exists_gl_smul_eq_of_rowSpace_eq (FullRank.linearIndependent N)
    (FullRank.linearIndependent M) h
  exact ⟨A, Subtype.ext hA⟩

/-- The reduced row echelon form as a canonical form for change of basis on
full-rank generator matrices. -/
noncomputable def rrefCanonicalForm : TorsorLib.CanonicalForm (GL (Fin k) F) (FullRank F k n) where
  canon := rref
  mem_orbit M := FullRank.mem_orbit_of_rowSpace_eq (rowSpace_rref M)
  orbit_iff M N := by
    constructor
    · intro h
      refine MulAction.orbit_eq_iff.mpr (FullRank.mem_orbit_of_rowSpace_eq ?_)
      rw [← rowSpace_rref M, h, rowSpace_rref N]
    · intro h
      obtain ⟨A, hA⟩ := MulAction.orbit_eq_iff.mp h
      have hMN : rowSpace M.1 = rowSpace N.1 := by
        rw [← hA, FullRank.val_gl_smul, rowSpace_gl_smul]
      exact Subtype.ext (rref_eq_of_isRREF M (isRREF_rref N) ((rowSpace_rref N).trans hMN.symm))

/-- The canonical form of `rrefCanonicalForm` is `rref`. -/
@[simp] theorem rrefCanonicalForm_canon (M : FullRank F k n) :
    (rrefCanonicalForm : TorsorLib.CanonicalForm (GL (Fin k) F) (FullRank F k n)).canon M =
      rref M := rfl

end LESS
