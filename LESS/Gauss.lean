/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import LESS.RREF

/-!
# Gauss–Jordan elimination

A computable reduced row echelon form. `gaussJordan M` processes the columns
from left to right. It keeps a list of pivot rows, each with its pivot
column, and a list of remaining rows. At column `c` it looks for a remaining
row `r` with `r c ≠ 0`; if there is one, it scales `r` to `r' := (r c)⁻¹ • r`,
subtracts `v c • r'` from every other row `v` (pivot or remaining, so `r`
itself becomes `0`), and appends `(c, r')` to the pivot rows. The output's
`i`-th row is the `i`-th pivot row, or `0` if there are fewer pivots.

The executable loop (`elimUpToVec`, `gaussJordanRows`) stores rows as
vectors, so a step costs `O(k · n)` field operations; `view_elimUpToVec`
proves it computes the rows of the specification loop `elimUpTo`, whose rows
are functions and which the correctness proof works with.

## Main results

* `gaussJordan_isRREF`, `rowSpace_gaussJordan` — for a generator matrix of
  full rank, the output is in RREF and generates the same code.
* `gaussJordan_eq_rref` — so it computes `rref` (`LESS.RREF`).
* `gaussJordanCanonicalForm` — a computable canonical form for change of
  basis on full-rank generator matrices, equal to `rrefCanonicalForm`.

The proof is an invariant of the column loop (`ElimInv`): the rows span the
code; remaining rows vanish on processed columns; pivot columns increase, and
each pivot row is `1` at its pivot, `0` at the other pivots and before its
pivot.
-/

@[expose] public section

namespace LESS

variable {F : Type} [Field F] [DecidableEq F] {k n : ℕ}

/-- The state of the elimination: pivot rows with their pivot columns, and the
remaining rows. -/
abbrev ElimState (F : Type) (n : ℕ) : Type :=
  List (Fin n × (Fin n → F)) × List (Fin n → F)

/-- Subtract `v c • r'` from `v`, clearing column `c` against the row `r'`. -/
def clearCol (c : Fin n) (r' v : Fin n → F) : Fin n → F := v - v c • r'

/-- Process column `c`. -/
def elimStep (c : Fin n) (s : ElimState F n) : ElimState F n :=
  match s.2.find? (fun r => r c != 0) with
  | none => s
  | some r =>
    let r' := (r c)⁻¹ • r
    (s.1.map (fun e => (e.1, clearCol c r' e.2)) ++ [(c, r')], s.2.map (clearCol c r'))

/-- Process the columns `0, …, m - 1`. -/
def elimUpTo (M : Matrix (Fin k) (Fin n) F) : ℕ → ElimState F n
  | 0 => ([], List.ofFn M)
  | m + 1 => if h : m < n then elimStep ⟨m, h⟩ (elimUpTo M m) else elimUpTo M m

/-! ## The executable loop

`elimStep` and `elimUpTo` above are the specification: their rows are
functions, which the proofs below use. Executed, a row that is a function
would be re-evaluated through every earlier update (the compiler compiles a
function-valued definition at its full arity, so nothing is stored). The
executable loop stores rows as vectors (`Vector F n`, backed by arrays), and
`view_elimUpToVec` shows it computes the same rows. -/

/-- The state of the executable loop: rows stored as vectors. -/
abbrev ElimStateVec (F : Type) (n : ℕ) : Type :=
  List (Fin n × Vector F n) × List (Vector F n)

/-- The rows of an executable state, read as functions. -/
def ElimStateVec.view (s : ElimStateVec F n) : ElimState F n :=
  (s.1.map fun e => (e.1, e.2.get), s.2.map Vector.get)

/-- `clearCol` on stored rows. -/
def clearColVec (c : Fin n) (r' v : Vector F n) : Vector F n :=
  Vector.ofFn fun d => v.get d - v.get c * r'.get d

/-- `elimStep` on stored rows. -/
def elimStepVec (c : Fin n) (s : ElimStateVec F n) : ElimStateVec F n :=
  match s.2.find? (fun r => r.get c != 0) with
  | none => s
  | some r =>
    let r' : Vector F n := Vector.ofFn fun d => (r.get c)⁻¹ * r.get d
    (s.1.map (fun e => (e.1, clearColVec c r' e.2)) ++ [(c, r')], s.2.map (clearColVec c r'))

/-- `elimUpTo` on stored rows. -/
def elimUpToVec (M : Matrix (Fin k) (Fin n) F) : ℕ → ElimStateVec F n
  | 0 => ([], List.ofFn fun i => Vector.ofFn (M i))
  | m + 1 => if h : m < n then elimStepVec ⟨m, h⟩ (elimUpToVec M m) else elimUpToVec M m

/-- The rows of the reduced row echelon form, as vectors, after processing
every column. Bind this once to read many entries. -/
def gaussJordanRows (M : Matrix (Fin k) (Fin n) F) : List (Vector F n) :=
  (elimUpToVec M n).1.map Prod.snd

/-- Gauss–Jordan elimination: the pivot rows after processing every column,
padded with zero rows. -/
def gaussJordan (M : Matrix (Fin k) (Fin n) F) : Matrix (Fin k) (Fin n) F :=
  fun i => ((gaussJordanRows M).getD i (Vector.replicate n 0)).get

/-! ## The loop invariant -/

/-- The vectors of a state. -/
def stateRows (s : ElimState F n) : Set (Fin n → F) :=
  {v | (∃ e ∈ s.1, e.2 = v) ∨ v ∈ s.2}

/-- The invariant after processing the columns below `m`, for the code `V`. -/
structure ElimInv (V : Submodule F (Fin n → F)) (m : ℕ) (s : ElimState F n) : Prop where
  /-- The rows span the code. -/
  span_eq : Submodule.span F (stateRows s) = V
  /-- Remaining rows vanish on the processed columns. -/
  rest_zero : ∀ v ∈ s.2, ∀ d : Fin n, d.val < m → v d = 0
  /-- Pivot columns increase along the list. -/
  sorted : (s.1.map Prod.fst).Pairwise (· < ·)
  /-- Pivot columns are processed columns. -/
  piv_lt : ∀ e ∈ s.1, e.1.val < m
  /-- A pivot row is `1` at its pivot. -/
  piv_one : ∀ e ∈ s.1, e.2 e.1 = 1
  /-- A pivot row is `0` at the other pivots. -/
  piv_other : ∀ e ∈ s.1, ∀ e' ∈ s.1, e.1 ≠ e'.1 → e.2 e'.1 = 0
  /-- A pivot row vanishes before its pivot. -/
  piv_before : ∀ e ∈ s.1, ∀ d, d < e.1 → e.2 d = 0

/-- The invariant holds before any column is processed. -/
theorem elimInv_zero (M : Matrix (Fin k) (Fin n) F) :
    ElimInv (rowSpace M) 0 (elimUpTo M 0) where
  span_eq := by
    simp only [elimUpTo, stateRows, List.not_mem_nil, false_and, exists_false, false_or]
    unfold rowSpace
    congr 1
    ext v
    exact List.mem_ofFn.trans Set.mem_range.symm
  rest_zero _ _ _ h := absurd h (Nat.not_lt_zero _)
  sorted := List.Pairwise.nil
  piv_lt _ h := absurd h List.not_mem_nil
  piv_one _ h := absurd h List.not_mem_nil
  piv_other _ h := absurd h List.not_mem_nil
  piv_before _ h := absurd h List.not_mem_nil

omit [DecidableEq F] in
/-- `clearCol c r' v` at column `d`. -/
@[simp] theorem clearCol_apply (c : Fin n) (r' v : Fin n → F) (d : Fin n) :
    clearCol c r' v d = v d - v c * r' d := rfl

/-! ## The executable loop computes the specification -/

omit [Field F] [DecidableEq F] in
/-- Reading a vector built by `Vector.ofFn`. -/
@[simp] theorem vector_get_ofFn (f : Fin n → F) (d : Fin n) : (Vector.ofFn f).get d = f d := by
  simp [Vector.get]
  rfl

omit [Field F] [DecidableEq F] in
/-- Reading a constant vector. -/
@[simp] theorem vector_get_replicate (a : F) (d : Fin n) : (Vector.replicate n a).get d = a := by
  simp [Vector.get]

omit [DecidableEq F] in
/-- `clearColVec` stores `clearCol`. -/
theorem get_clearColVec (c : Fin n) (r' v : Vector F n) :
    (clearColVec c r' v).get = clearCol c r'.get v.get := by
  funext d
  simp [clearColVec]

/-- One executable step is one specification step. -/
theorem view_elimStepVec (c : Fin n) (s : ElimStateVec F n) :
    (elimStepVec c s).view = elimStep c s.view := by
  unfold elimStepVec elimStep ElimStateVec.view
  rw [List.find?_map]
  rcases hfind : s.2.find? (fun r => r.get c != 0) with _ | r
  · have h : s.2.find? ((fun r : Fin n → F => r c != 0) ∘ Vector.get) = none := hfind
    rw [hfind, h]
    rfl
  · have h : s.2.find? ((fun r : Fin n → F => r c != 0) ∘ Vector.get) = some r := hfind
    have hr' : (Vector.ofFn fun d => (r.get c)⁻¹ * r.get d : Vector F n).get =
        (r.get c)⁻¹ • r.get := by
      funext d
      simp
    rw [hfind, h]
    simp only [Option.map_some, List.map_append, List.map_map, List.map_cons, List.map_nil,
      Function.comp_def, get_clearColVec, hr']

/-- The executable loop computes the rows of the specification. -/
theorem view_elimUpToVec (M : Matrix (Fin k) (Fin n) F) :
    ∀ m, (elimUpToVec M m).view = elimUpTo M m
  | 0 => by
    simp only [elimUpToVec, elimUpTo, ElimStateVec.view, List.map_nil, List.map_ofFn,
      Function.comp_def]
    congr 2
    funext i d
    exact vector_get_ofFn _ _
  | m + 1 => by
    by_cases h : m < n
    · simp only [elimUpToVec, elimUpTo, h, dite_true, view_elimStepVec, view_elimUpToVec M m]
    · simp only [elimUpToVec, elimUpTo, h, dite_false, view_elimUpToVec M m]

/-- `gaussJordan` reads the rows of the specification. -/
theorem gaussJordan_eq_elimUpTo (M : Matrix (Fin k) (Fin n) F) :
    gaussJordan M = fun i : Fin k => ((elimUpTo M n).1.map Prod.snd).getD i 0 := by
  funext i
  rw [← view_elimUpToVec]
  simp only [gaussJordan, gaussJordanRows, ElimStateVec.view, List.map_map, Function.comp_def]
  rw [show (0 : Fin n → F) = (Vector.replicate n (0 : F)).get from by funext; simp,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map]
  cases (elimUpToVec M n).1[(i : ℕ)]? <;> rfl

/-- One column step preserves the invariant. -/
theorem ElimInv.elimStep {V : Submodule F (Fin n → F)} {m : ℕ} {s : ElimState F n}
    (hs : ElimInv V m s) (hm : m < n) : ElimInv V (m + 1) (elimStep ⟨m, hm⟩ s) := by
  set c : Fin n := ⟨m, hm⟩ with hc
  have hlt : ∀ d : Fin n, d.val < m + 1 → d.val < m ∨ d = c := by
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | h
    · exact Or.inl h
    · exact Or.inr (Fin.ext h)
  unfold LESS.elimStep
  rcases hfind : s.2.find? (fun r => r c != 0) with _ | r
  · -- no row is nonzero at `c`
    rw [hfind]
    have hzero : ∀ v ∈ s.2, v c = 0 := by
      intro v hv
      have := List.find?_eq_none.mp hfind v hv
      simpa using this
    refine ⟨hs.span_eq, fun v hv d hd => ?_, hs.sorted,
      fun e he => Nat.lt_succ_of_lt (hs.piv_lt e he),
      hs.piv_one, hs.piv_other, hs.piv_before⟩
    rcases hlt d hd with h | rfl
    · exact hs.rest_zero v hv d h
    · exact hzero v hv
  · -- a pivot row `r`
    rw [hfind]
    dsimp only
    have hr : r ∈ s.2 := List.mem_of_find?_eq_some hfind
    have hrc : r c ≠ 0 := by simpa using List.find?_some hfind
    set r' : Fin n → F := (r c)⁻¹ • r with hr'
    have hr'c : r' c = 1 := by simp [hr', hrc]
    have hr'd : ∀ d : Fin n, d.val < m → r' d = 0 := fun d hd => by
      simp [hr', hs.rest_zero r hr d hd]
    have hr'span : r' ∈ Submodule.span F (stateRows s) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr hr))
    have hmem : ∀ e' : Fin n × (Fin n → F),
        e' ∈ s.1.map (fun e => (e.1, clearCol c r' e.2)) ++ [(c, r')] ↔
          (∃ e ∈ s.1, (e.1, clearCol c r' e.2) = e') ∨ e' = (c, r') := by
      intro e'
      simp only [List.mem_append, List.mem_map, List.mem_singleton]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- span
      rw [← hs.span_eq]
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro v (⟨e', he', rfl⟩ | hv)
        · rcases (hmem e').mp he' with ⟨e, he, rfl⟩ | rfl
          · exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl ⟨e, he, rfl⟩))
              (Submodule.smul_mem _ _ hr'span)
          · exact hr'span
        · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
          exact Submodule.sub_mem _ (Submodule.subset_span (Or.inr hv₀))
            (Submodule.smul_mem _ _ hr'span)
      · have hr'new : r' ∈ Submodule.span F
            (stateRows (s.1.map (fun e => (e.1, clearCol c r' e.2)) ++ [(c, r')],
              s.2.map (clearCol c r'))) :=
          Submodule.subset_span (Or.inl ⟨(c, r'), (hmem _).mpr (Or.inr rfl), rfl⟩)
        refine Submodule.span_le.mpr ?_
        rintro v (⟨e, he, rfl⟩ | hv)
        · have hsplit : e.2 = clearCol c r' e.2 + e.2 c • r' := by
            simp [clearCol]
          rw [hsplit]
          exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨_,
            (hmem _).mpr (Or.inl ⟨e, he, rfl⟩), rfl⟩)) (Submodule.smul_mem _ _ hr'new)
        · have hsplit : v = clearCol c r' v + v c • r' := by simp [clearCol]
          rw [hsplit]
          exact Submodule.add_mem _ (Submodule.subset_span (Or.inr (List.mem_map_of_mem hv)))
            (Submodule.smul_mem _ _ hr'new)
    · -- remaining rows vanish on processed columns
      intro v hv d hd
      obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      rw [clearCol_apply]
      rcases hlt d hd with h | rfl
      · rw [hs.rest_zero v₀ hv₀ d h, hr'd d h, mul_zero, sub_zero]
      · rw [hr'c, mul_one, sub_self]
    · -- sorted
      rw [List.map_append, List.map_map]
      refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · exact hs.sorted
      · intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
        exact hs.piv_lt e he
    · intro e' he'
      rcases (hmem e').mp he' with ⟨e, he, rfl⟩ | rfl
      · exact Nat.lt_succ_of_lt (hs.piv_lt e he)
      · exact Nat.lt_succ_self m
    · intro e' he'
      rcases (hmem e').mp he' with ⟨e, he, rfl⟩ | rfl
      · simp [hs.piv_one e he, hr'd e.1 (hs.piv_lt e he)]
      · exact hr'c
    · intro e₁ he₁ e₂ he₂ hne
      rcases (hmem e₁).mp he₁ with ⟨e, he, rfl⟩ | rfl <;>
        rcases (hmem e₂).mp he₂ with ⟨e', he', rfl⟩ | rfl
      · simp [hs.piv_other e he e' he' hne, hr'd e'.1 (hs.piv_lt e' he')]
      · simp [hr'c]
      · exact hr'd e'.1 (hs.piv_lt e' he')
      · exact absurd rfl hne
    · intro e' he' d hd
      rcases (hmem e').mp he' with ⟨e, he, rfl⟩ | rfl
      · have hdm : d.val < m := lt_trans hd (hs.piv_lt e he)
        simp [hs.piv_before e he d hd, hr'd d hdm]
      · exact hr'd d hd

/-- The invariant holds after processing the columns below `m`. -/
theorem elimInv_elimUpTo (M : Matrix (Fin k) (Fin n) F) :
    ∀ m, m ≤ n → ElimInv (rowSpace M) m (elimUpTo M m)
  | 0, _ => elimInv_zero M
  | m + 1, h => by
    have hm : m < n := h
    simp only [elimUpTo, hm, dite_true]
    exact (elimInv_elimUpTo M m hm.le).elimStep hm

/-! ## Correctness -/

section correctness

variable (M : Matrix (Fin k) (Fin n) F)

/-- The pivot rows after processing every column. -/
abbrev gaussPivots : List (Fin n × (Fin n → F)) := (elimUpTo M n).1

/-- The invariant after every column. -/
theorem elimInv_final : ElimInv (rowSpace M) n (elimUpTo M n) := elimInv_elimUpTo M n le_rfl

/-- The pivot columns increase. -/
theorem gaussPivots_strictMono :
    StrictMono fun j : Fin (gaussPivots M).length => ((gaussPivots M)[j]).1 := by
  intro i j hij
  have h := List.pairwise_iff_getElem.mp (elimInv_final M).sorted i j
    (by simp) (by simp) hij
  simpa using h

/-- Pivot row `j` leads at its pivot column. -/
theorem gaussPivots_isLead (j : Fin (gaussPivots M).length) :
    IsLead ((gaussPivots M)[j]).2 ((gaussPivots M)[j]).1 := by
  have hmem : (gaussPivots M)[j] ∈ gaussPivots M := List.getElem_mem _
  refine ⟨?_, (elimInv_final M).piv_before _ hmem⟩
  rw [(elimInv_final M).piv_one _ hmem]
  exact one_ne_zero

/-- The pivot rows span the code of `M`: after every column is processed, the
remaining rows are zero. -/
theorem span_gaussPivots :
    Submodule.span F (Set.range fun j : Fin (gaussPivots M).length => ((gaussPivots M)[j]).2) =
      rowSpace M := by
  rw [← (elimInv_final M).span_eq]
  apply le_antisymm
  · exact Submodule.span_mono (by
      rintro _ ⟨j, rfl⟩
      exact Or.inl ⟨_, List.getElem_mem _, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro v (⟨e, he, rfl⟩ | hv)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · have hv0 : v = 0 := funext fun d => (elimInv_final M).rest_zero v hv d d.2
      rw [hv0]
      exact Submodule.zero_mem _

/-- With full-rank input there are exactly `k` pivots. -/
theorem length_gaussPivots (hM : Module.finrank F (rowSpace M) = k) :
    (gaussPivots M).length = k := by
  have hli : LinearIndependent F fun j : Fin (gaussPivots M).length => ((gaussPivots M)[j]).2 :=
    linearIndependent_of_isLead (gaussPivots_strictMono M).injective (gaussPivots_isLead M)
  have := finrank_span_eq_card hli
  rw [span_gaussPivots, hM, Fintype.card_fin] at this
  exact this.symm

/-- For full-rank input, row `i` of `gaussJordan M` is the `i`-th pivot row. -/
theorem gaussJordan_apply (hM : Module.finrank F (rowSpace M) = k) (i : Fin k) :
    gaussJordan M i = ((gaussPivots M)[i.val]'(by rw [length_gaussPivots M hM]; exact i.2)).2 := by
  have hi : i.val < (gaussPivots M).length := by rw [length_gaussPivots M hM]; exact i.2
  rw [gaussJordan_eq_elimUpTo]
  simp [List.getD_eq_getElem?_getD, hi]

/-- The output of `gaussJordan` is row `Fin.cast` of the pivot rows. -/
theorem gaussJordan_eq_comp (hM : Module.finrank F (rowSpace M) = k) :
    gaussJordan M = (fun j : Fin (gaussPivots M).length => ((gaussPivots M)[j]).2) ∘
      Fin.cast (length_gaussPivots M hM).symm := by
  funext i
  exact gaussJordan_apply M hM i

/-- **Correctness, row echelon form.** For full-rank input, `gaussJordan M` is
in reduced row echelon form. -/
theorem gaussJordan_isRREF (hM : Module.finrank F (rowSpace M) = k) :
    IsRREF (gaussJordan M) := by
  set e := Fin.cast (length_gaussPivots M hM).symm
  have hmono := gaussPivots_strictMono M
  refine ⟨fun i => ((gaussPivots M)[e i]).1, ⟨fun a b hab => hmono hab, ?_, ?_⟩⟩
  · intro i j
    rw [gaussJordan_eq_comp M hM, Function.comp_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      exact (elimInv_final M).piv_one _ (List.getElem_mem _)
    · rw [ite_eq_right hij]
      refine (elimInv_final M).piv_other _ (List.getElem_mem _) _ (List.getElem_mem _) ?_
      intro h
      exact hij (Fin.ext (by simpa [e] using congrArg Fin.val (hmono.injective h)))
  · intro i c hc
    rw [gaussJordan_eq_comp M hM, Function.comp_apply]
    exact (elimInv_final M).piv_before _ (List.getElem_mem _) c hc

/-- **Correctness, code.** For full-rank input, `gaussJordan M` generates the
code of `M`. -/
theorem rowSpace_gaussJordan (hM : Module.finrank F (rowSpace M) = k) :
    rowSpace (gaussJordan M) = rowSpace M := by
  rw [rowSpace, gaussJordan_eq_comp M hM]
  have hsurj : Function.Surjective (Fin.cast (length_gaussPivots M hM).symm) :=
    (finCongr (length_gaussPivots M hM).symm).surjective
  rw [hsurj.range_comp]
  exact span_gaussPivots M

end correctness

/-! ## A computable canonical form -/

/-- Gauss–Jordan elimination on full-rank generator matrices. -/
def FullRank.gaussJordan (M : FullRank F k n) : FullRank F k n :=
  ⟨LESS.gaussJordan M.1, by rw [rowSpace_gaussJordan _ M.2]; exact M.2⟩

/-- **Gauss–Jordan elimination computes the RREF.** -/
theorem FullRank.gaussJordan_eq_rref (M : FullRank F k n) : M.gaussJordan = rref M :=
  Subtype.ext (rref_eq_of_isRREF M (gaussJordan_isRREF _ M.2) (rowSpace_gaussJordan _ M.2)).symm

/-- Gauss–Jordan elimination as a computable canonical form for change of
basis on full-rank generator matrices. It agrees with `rrefCanonicalForm`. -/
def gaussJordanCanonicalForm : TorsorLib.CanonicalForm (GL (Fin k) F) (FullRank F k n) where
  canon := FullRank.gaussJordan
  mem_orbit M := by
    rw [FullRank.gaussJordan_eq_rref]
    exact rrefCanonicalForm.mem_orbit M
  orbit_iff M N := by
    rw [FullRank.gaussJordan_eq_rref, FullRank.gaussJordan_eq_rref]
    exact rrefCanonicalForm.orbit_iff M N

/-- `gaussJordanCanonicalForm` and `rrefCanonicalForm` have the same canonical
forms. -/
theorem gaussJordanCanonicalForm_canon (M : FullRank F k n) :
    (gaussJordanCanonicalForm : TorsorLib.CanonicalForm (GL (Fin k) F) (FullRank F k n)).canon M =
      (rrefCanonicalForm : TorsorLib.CanonicalForm (GL (Fin k) F) (FullRank F k n)).canon M :=
  FullRank.gaussJordan_eq_rref M

end LESS
