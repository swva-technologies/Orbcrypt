/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.CryptoFoundations.SigmaProtocol
public import VCVio.EvalDist.Monad.Branch
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Measure
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Parallel repetition of Σ-protocols

Generic constructions on VCVio Σ-protocols over `ProbComp`, for a fixed
statement type and relation:

* `sigmaUnit` — the protocol with one-point commitment, challenge and
  response spaces; it verifies everything.
* `sigmaProd σ₁ σ₂` — run `σ₁` and `σ₂` side by side on the same statement and
  witness, with a pair of independent challenges; accept when both accept.
* `sigmaMap σ eC eP eCh eR` — `σ` with its commitment, prover-state, challenge
  and response types renamed along equivalences.
* `sigmaParallel σ t` — `t` independent copies of `σ`, with commitments,
  challenges and responses indexed by `Fin t`, built from the three above by
  recursion on `t` along `Fin.consEquiv`.

## Main results

Each construction preserves perfect completeness, special soundness and
perfect HVZK. Commitment predictability bounds multiply under `sigmaProd`, so
`sigmaParallel σ t` has predictability `β ^ t` when `σ` has `β`
(`sigmaParallel_simCommitPredictability`). Its challenge space
`Fin t → Chal` has `|Chal| ^ t` elements, which is what makes the
Fiat–Shamir bound meaningful.

These constructions are generic in the Σ-protocol and are candidates for
upstreaming to VCVio (plan § 7.4, milestone 2C).
-/

@[expose] public section

open OracleSpec OracleComp
open scoped ENNReal

namespace TorsorSig

variable {Stmt Wit : Type} {rel : Stmt → Wit → Bool}

section completeness

variable {Commit PrvState Chal Resp : Type}

/-- Perfect completeness in terms of supports: every honest commitment and
every honest response to every challenge verify. -/
theorem perfectlyComplete_iff_forall_support
    (σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel) :
    σ.PerfectlyComplete ↔ ∀ x w, rel x w = true → ∀ ω, ∀ pc sc,
      (pc, sc) ∈ support (σ.commit x w) → ∀ π ∈ support (σ.respond x w sc ω),
        σ.verify x pc ω π = true := by
  refine forall_congr' fun x => forall_congr' fun w => forall_congr' fun _ =>
    forall_congr' fun ω => ?_
  constructor
  · intro H pc sc hp π hπ
    refine (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mp H _ ?_
    simp only [mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨(pc, sc), hp, π, hπ, rfl⟩
  · intro H
    apply (evalDist_apply_setOf_eq_one_iff_forall_mem_support _ (· = true)).mpr
    intro b hb
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hb
    obtain ⟨⟨pc, sc⟩, hp, π, hπ, rfl⟩ := hb
    exact H pc sc hp π hπ

end completeness

/-! ## The trivial protocol -/

section unit

variable [SampleableType Wit]

/-- The trivial Σ-protocol: one-point commitment, state, challenge and response
spaces, and a verifier that accepts everything. It is the zero-round case of
`sigmaParallel`. Its extractor is never run on distinct challenges, since
there are none; it samples a witness so that no inhabitant needs to be named. -/
def sigmaUnit : SigmaProtocol ProbComp Stmt Wit Unit Unit Unit Unit rel where
  commit _ _ := pure ((), ())
  respond _ _ _ _ := pure ()
  verify _ _ _ _ := true
  sim _ := pure ()
  extract _ _ _ _ := $ᵗ Wit

/-- The transcript simulator of `sigmaUnit`. -/
def unitSimTranscript (_x : Stmt) : ProbComp (Unit × Unit × Unit) := pure ((), (), ())

/-- The trivial protocol is perfectly complete: its verifier accepts everything. -/
theorem sigmaUnit_perfectlyComplete :
    (sigmaUnit (Stmt := Stmt) (Wit := Wit) (rel := rel)).PerfectlyComplete := by
  rw [perfectlyComplete_iff_forall_support]
  intros
  rfl

/-- The trivial protocol is specially sound, vacuously: its challenge space has one
element, so there are no two distinct challenges. -/
theorem sigmaUnit_speciallySound :
    SigmaProtocol.SpeciallySound (sigmaUnit (Stmt := Stmt) (Wit := Wit) (rel := rel)) := by
  intro _ _ ω₁ ω₂ _ _ hne
  exact absurd rfl hne

/-- The trivial protocol is perfectly HVZK: both transcripts are the single point
`((), (), ())`. -/
theorem sigmaUnit_perfectHVZK :
    (sigmaUnit (Stmt := Stmt) (Wit := Wit) (rel := rel)).PerfectHVZK unitSimTranscript := by
  intro x w _
  simp only [ChallengeVerifyProtocol.realTranscript_probComp, sigmaUnit, pure_bind]
  show ($ᵗ Unit >>= fun _ => (pure ((), (), ()) : ProbComp _)) =ᵈ unitSimTranscript x
  exact OracleComp.EvalDistEq.bind_const (spec := unifSpec) _ _

/-- The trivial protocol has commitment predictability `1`, the bound every
probability satisfies. -/
theorem sigmaUnit_simCommitPredictability :
    (sigmaUnit (Stmt := Stmt) (Wit := Wit) (rel := rel)).simCommitPredictability
      unitSimTranscript 1 :=
  fun _ _ => prEvent_le_one _

end unit

/-! ## Side-by-side composition -/

section prod

variable {C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ : Type}

/-- Run `σ₁` and `σ₂` side by side on the same statement and witness. The
challenge is a pair, drawn uniformly, so the two halves are independent; the
verifier accepts when both halves accept. Two accepting transcripts with
different challenges differ in at least one half, and the extractor of that
half is run. -/
def sigmaProd [DecidableEq Ch₁]
    (σ₁ : SigmaProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel)
    (σ₂ : SigmaProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel) :
    SigmaProtocol ProbComp Stmt Wit (C₁ × C₂) (P₁ × P₂) (Ch₁ × Ch₂) (R₁ × R₂) rel where
  commit x w := do
    let a ← σ₁.commit x w
    let b ← σ₂.commit x w
    pure ((a.1, b.1), (a.2, b.2))
  respond x w s c := do
    let r ← σ₁.respond x w s.1 c.1
    let q ← σ₂.respond x w s.2 c.2
    pure (r, q)
  verify x y c r := σ₁.verify x y.1 c.1 r.1 && σ₂.verify x y.2 c.2 r.2
  sim x := do
    let a ← σ₁.sim x
    let b ← σ₂.sim x
    pure (a, b)
  extract c r c' r' :=
    if c.1 ≠ c'.1 then σ₁.extract c.1 r.1 c'.1 r'.1 else σ₂.extract c.2 r.2 c'.2 r'.2

/-- The transcript simulator of `sigmaProd`: run both simulators independently
and pair the results. -/
def prodSimTranscript (S₁ : Stmt → ProbComp (C₁ × Ch₁ × R₁))
    (S₂ : Stmt → ProbComp (C₂ × Ch₂ × R₂)) (x : Stmt) :
    ProbComp ((C₁ × C₂) × (Ch₁ × Ch₂) × (R₁ × R₂)) := do
  let t₁ ← S₁ x
  let t₂ ← S₂ x
  pure ((t₁.1, t₂.1), (t₁.2.1, t₂.2.1), (t₁.2.2, t₂.2.2))

variable [DecidableEq Ch₁]
  {σ₁ : SigmaProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel}
  {σ₂ : SigmaProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel}

/-- Side-by-side composition preserves perfect completeness: each half of an
honest transcript verifies. -/
theorem sigmaProd_perfectlyComplete (h₁ : σ₁.PerfectlyComplete) (h₂ : σ₂.PerfectlyComplete) :
    (sigmaProd σ₁ σ₂).PerfectlyComplete := by
  rw [perfectlyComplete_iff_forall_support] at h₁ h₂ ⊢
  intro x w hw ω pc sc hp π hπ
  simp only [sigmaProd, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hp hπ
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hp
  obtain ⟨r, hr, q, hq, rfl⟩ := hπ
  simp only [sigmaProd, Bool.and_eq_true]
  exact ⟨h₁ x w hw ω.1 a.1 a.2 ha r hr, h₂ x w hw ω.2 b.1 b.2 hb q hq⟩

/-- Side-by-side composition preserves special soundness: distinct challenge
pairs differ in one half, and that half's extractor returns a witness. -/
theorem sigmaProd_speciallySound (h₁ : SigmaProtocol.SpeciallySound σ₁)
    (h₂ : SigmaProtocol.SpeciallySound σ₂) :
    SigmaProtocol.SpeciallySound (sigmaProd σ₁ σ₂) := by
  intro x y c c' r r' hne hv hv' w hw
  simp only [sigmaProd, Bool.and_eq_true] at hv hv' hw
  by_cases h : c.1 = c'.1
  · rw [ite_eq_right_of_eq_false _ _ (by simp [h])] at hw
    have h2 : c.2 ≠ c'.2 := fun h2 => hne (Prod.ext h h2)
    exact h₂ x y.2 c.2 c'.2 r.2 r'.2 h2 hv.2 hv'.2 w hw
  · rw [ite_eq_left_of_eq_true _ _ (by simp [h])] at hw
    exact h₁ x y.1 c.1 c'.1 r.1 r'.1 h hv.1 hv'.1 w hw

/-- Reordering independent draws: the honest run of the composed protocol
(both commitments, both challenges, both responses) has the same distribution
as running the first protocol to the end and then the second. -/
theorem evalDistEq_interleave {α₁ α₂ β₁ β₂ γ₁ γ₂ δ : Type}
    (c₁ : ProbComp α₁) (c₂ : ProbComp α₂) (u₁ : ProbComp β₁) (u₂ : ProbComp β₂)
    (r₁ : α₁ → β₁ → ProbComp γ₁) (r₂ : α₂ → β₂ → ProbComp γ₂)
    (k : α₁ → α₂ → β₁ → β₂ → γ₁ → γ₂ → δ) :
    (do
      let a ← c₁
      let b ← c₂
      let ω₁ ← u₁
      let ω₂ ← u₂
      let π₁ ← r₁ a ω₁
      let π₂ ← r₂ b ω₂
      pure (k a b ω₁ ω₂ π₁ π₂)) =ᵈ
    (do
      let a ← c₁
      let ω₁ ← u₁
      let π₁ ← r₁ a ω₁
      let b ← c₂
      let ω₂ ← u₂
      let π₂ ← r₂ b ω₂
      pure (k a b ω₁ ω₂ π₁ π₂)) := by
  refine EvalDistEq.bind_right c₁ fun a => ?_
  refine (EvalDistEq.bind_right c₂ fun b => EvalDistEq.bind_right u₁ fun ω₁ =>
    OracleComp.EvalDistEq.bind_bind_swap u₂ (r₁ a ω₁) _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap c₂ u₁ _).trans ?_
  exact EvalDistEq.bind_right u₁ fun ω₁ => OracleComp.EvalDistEq.bind_bind_swap c₂ (r₁ a ω₁) _

/-- Side-by-side composition preserves perfect HVZK: after reordering the
independent draws (`evalDistEq_interleave`), the honest transcript is two
independent honest transcripts, each replaced by its simulator. -/
theorem sigmaProd_perfectHVZK [SampleableType Ch₁] [SampleableType Ch₂] {S₁ : Stmt → ProbComp (C₁ × Ch₁ × R₁)}
    {S₂ : Stmt → ProbComp (C₂ × Ch₂ × R₂)}
    (h₁ : σ₁.PerfectHVZK S₁) (h₂ : σ₂.PerfectHVZK S₂) :
    (sigmaProd σ₁ σ₂).PerfectHVZK (prodSimTranscript S₁ S₂) := by
  intro x w hw
  have hreal : (sigmaProd σ₁ σ₂).realTranscript x w =ᵈ
      (do
        let t₁ ← σ₁.realTranscript x w
        let t₂ ← σ₂.realTranscript x w
        pure ((t₁.1, t₂.1), (t₁.2.1, t₂.2.1), (t₁.2.2, t₂.2.2))) := by
    simp only [ChallengeVerifyProtocol.realTranscript_probComp, sigmaProd,
      SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    exact evalDistEq_interleave _ _ _ _ _ _ _
  refine hreal.trans ?_
  unfold prodSimTranscript
  exact ((h₁ x w hw).bind_left _).trans
    (EvalDistEq.bind_right _ fun _ => (h₂ x w hw).bind_left _)

/-- Predictability bounds multiply under side-by-side composition: the two
simulated commitments are independent, so a pair is hit with probability at
most `β₁ * β₂`. -/
theorem sigmaProd_simCommitPredictability {S₁ : Stmt → ProbComp (C₁ × Ch₁ × R₁)}
    {S₂ : Stmt → ProbComp (C₂ × Ch₂ × R₂)} {β₁ β₂ : ℝ≥0∞}
    (h₁ : σ₁.simCommitPredictability S₁ β₁) (h₂ : σ₂.simCommitPredictability S₂ β₂) :
    (sigmaProd σ₁ σ₂).simCommitPredictability (prodSimTranscript S₁ S₂) (β₁ * β₂) := by
  classical
  intro x y
  unfold prodSimTranscript
  rw [prEvent_bind_eq_mul_of_ite (S₁ x) _ (fun t₁ => t₁.1 = y.1) _ (S₂ x)
    (fun t₂ => t₂.1 = y.2) fun t₁ => by
      by_cases ht : t₁.1 = y.1 <;> simp [ht, prEvent_norm, Prod.ext_iff]]
  exact mul_le_mul' (h₁ x y.1) (h₂ x y.2)

end prod

/-! ## Renaming the message spaces -/

section map

variable {C P Ch R C' P' Ch' R' : Type}

/-- `σ` with its commitment, prover-state, challenge and response types renamed
along equivalences. The new prover and verifier translate back, run `σ`, and
translate forward. -/
def sigmaMap (σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel)
    (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R') :
    SigmaProtocol ProbComp Stmt Wit C' P' Ch' R' rel where
  commit x w := (fun p => (eC p.1, eP p.2)) <$> σ.commit x w
  respond x w s c := eR <$> σ.respond x w (eP.symm s) (eCh.symm c)
  verify x y c r := σ.verify x (eC.symm y) (eCh.symm c) (eR.symm r)
  sim x := eC <$> σ.sim x
  extract c r c' r' := σ.extract (eCh.symm c) (eR.symm r) (eCh.symm c') (eR.symm r')

/-- The transcript simulator of `sigmaMap`: the simulator of `σ`, renamed. -/
def mapSimTranscript (eC : C ≃ C') (eCh : Ch ≃ Ch') (eR : R ≃ R')
    (S : Stmt → ProbComp (C × Ch × R)) (x : Stmt) : ProbComp (C' × Ch' × R') :=
  (fun t => (eC t.1, eCh t.2.1, eR t.2.2)) <$> S x

variable {σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel}
  (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R')

/-- Renaming preserves perfect completeness. -/
theorem sigmaMap_perfectlyComplete (h : σ.PerfectlyComplete) :
    (sigmaMap σ eC eP eCh eR).PerfectlyComplete := by
  rw [perfectlyComplete_iff_forall_support] at h ⊢
  intro x w hw ω pc sc hp π hπ
  simp only [sigmaMap, support_map, Set.mem_image, Prod.mk.injEq] at hp hπ
  obtain ⟨p, hp, rfl, rfl⟩ := hp
  obtain ⟨r, hr, rfl⟩ := hπ
  simp only [sigmaMap, Equiv.symm_apply_apply] at hr ⊢
  exact h x w hw _ p.1 p.2 hp r hr

/-- Renaming preserves special soundness: distinct renamed challenges come from
distinct original challenges. -/
theorem sigmaMap_speciallySound (h : SigmaProtocol.SpeciallySound σ) :
    SigmaProtocol.SpeciallySound (sigmaMap σ eC eP eCh eR) := by
  intro x y c c' r r' hne hv hv' w hw
  exact h x (eC.symm y) (eCh.symm c) (eCh.symm c') (eR.symm r) (eR.symm r')
    (fun heq => hne (eCh.symm.injective heq)) hv hv' w hw

/-- Renaming preserves perfect HVZK. The renamed challenge is uniform because
`eCh` is a bijection (`SampleableType.map_uniformSample_evalDistEq_of_bijective`). -/
theorem sigmaMap_perfectHVZK [SampleableType Ch] [SampleableType Ch']
    {S : Stmt → ProbComp (C × Ch × R)} (h : σ.PerfectHVZK S) :
    (sigmaMap σ eC eP eCh eR).PerfectHVZK (mapSimTranscript eC eCh eR S) := by
  intro x w hw
  have hreal : (sigmaMap σ eC eP eCh eR).realTranscript x w =ᵈ
      (fun t => (eC t.1, eCh t.2.1, eR t.2.2)) <$> σ.realTranscript x w := by
    simp only [ChallengeVerifyProtocol.realTranscript_probComp, sigmaMap, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    refine EvalDistEq.bind_right _ fun p => ?_
    have hu := (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (α := Ch) eCh.bijective).symm
    refine (hu.bind_left _).trans ?_
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
      Equiv.symm_apply_apply]
    exact EvalDistEq.rfl
  exact hreal.trans ((h x w hw).map _)

/-- Renaming preserves the commitment predictability bound: `eC` is injective,
so hitting `y` is hitting `eC.symm y` before renaming. -/
theorem sigmaMap_simCommitPredictability {S : Stmt → ProbComp (C × Ch × R)} {β : ℝ≥0∞}
    (h : σ.simCommitPredictability S β) :
    (sigmaMap σ eC eP eCh eR).simCommitPredictability (mapSimTranscript eC eCh eR S) β := by
  intro x y
  unfold mapSimTranscript
  rw [prEvent_map]
  simpa only [Function.comp_apply, ← Equiv.eq_symm_apply] using h x (eC.symm y)

end map

/-! ## `t`-fold parallel repetition -/

section parallel

variable [SampleableType Wit] {C P Ch R : Type} [DecidableEq Ch]

/-- `t` independent copies of `σ` on the same statement and witness, with
commitments, prover states, challenges and responses indexed by `Fin t`. The
verifier accepts when every copy accepts. Defined by recursion on `t`: no
copies is `sigmaUnit`, and `t + 1` copies are `σ` beside `t` copies, renamed
along `Fin.consEquiv`. -/
def sigmaParallel (σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel) :
    (t : ℕ) → SigmaProtocol ProbComp Stmt Wit (Fin t → C) (Fin t → P) (Fin t → Ch) (Fin t → R) rel
  | 0 => sigmaMap sigmaUnit (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
  | t + 1 => sigmaMap (sigmaProd σ (sigmaParallel σ t)) (Fin.consEquiv fun _ => C)
      (Fin.consEquiv fun _ => P) (Fin.consEquiv fun _ => Ch) (Fin.consEquiv fun _ => R)

/-- The transcript simulator of `sigmaParallel σ t`, built from a simulator
`S` of `σ`: `t` independent runs of `S`. -/
def parallelSimTranscript (S : Stmt → ProbComp (C × Ch × R)) :
    (t : ℕ) → Stmt → ProbComp ((Fin t → C) × (Fin t → Ch) × (Fin t → R))
  | 0 => mapSimTranscript (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      (Equiv.ofUnique _ _) unitSimTranscript
  | t + 1 => mapSimTranscript (Fin.consEquiv fun _ => C) (Fin.consEquiv fun _ => Ch)
      (Fin.consEquiv fun _ => R) (prodSimTranscript S (parallelSimTranscript S t))

variable {σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel}

/-- `t` copies of a perfectly complete protocol are perfectly complete. -/
theorem sigmaParallel_perfectlyComplete (h : σ.PerfectlyComplete) (t : ℕ) :
    (sigmaParallel σ t).PerfectlyComplete := by
  induction t with
  | zero => exact sigmaMap_perfectlyComplete _ _ _ _ sigmaUnit_perfectlyComplete
  | succ t ih => exact sigmaMap_perfectlyComplete _ _ _ _ (sigmaProd_perfectlyComplete h ih)

/-- `t` copies of a specially sound protocol are specially sound. -/
theorem sigmaParallel_speciallySound (h : SigmaProtocol.SpeciallySound σ) (t : ℕ) :
    SigmaProtocol.SpeciallySound (sigmaParallel σ t) := by
  induction t with
  | zero => exact sigmaMap_speciallySound _ _ _ _ sigmaUnit_speciallySound
  | succ t ih => exact sigmaMap_speciallySound _ _ _ _ (sigmaProd_speciallySound h ih)

/-- `t` copies of a perfectly HVZK protocol are perfectly HVZK, with `t`
independent runs of the simulator (`parallelSimTranscript`). -/
theorem sigmaParallel_perfectHVZK [SampleableType Ch] {S : Stmt → ProbComp (C × Ch × R)}
    (h : σ.PerfectHVZK S) (t : ℕ) :
    (sigmaParallel σ t).PerfectHVZK (parallelSimTranscript S t) := by
  induction t with
  | zero => exact sigmaMap_perfectHVZK _ _ _ _ sigmaUnit_perfectHVZK
  | succ t ih => exact sigmaMap_perfectHVZK _ _ _ _ (sigmaProd_perfectHVZK h ih)

/-- Predictability bounds multiply: `t` copies of a protocol with commitment
predictability `β` have predictability `β ^ t`. -/
theorem sigmaParallel_simCommitPredictability {S : Stmt → ProbComp (C × Ch × R)}
    {β : ℝ≥0∞} (h : σ.simCommitPredictability S β) (t : ℕ) :
    (sigmaParallel σ t).simCommitPredictability (parallelSimTranscript S t) (β ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact sigmaMap_simCommitPredictability _ _ _ _ sigmaUnit_simCommitPredictability
  | succ t ih =>
    rw [pow_succ']
    exact sigmaMap_simCommitPredictability _ _ _ _ (sigmaProd_simCommitPredictability h ih)

end parallel

end TorsorSig
