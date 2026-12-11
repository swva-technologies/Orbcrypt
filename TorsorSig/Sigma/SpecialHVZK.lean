/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import TorsorSig.Sigma.Parallel
public import VCVio.CryptoFoundations.SigmaProtocol.ChallengeRestriction

/-!
# Special HVZK and restricted challenge sets

A Σ-protocol has *special* HVZK when a simulator, given the statement **and
the challenge**, reproduces the joint distribution of the honest commitment
and response to that challenge. Ordinary HVZK, where the challenge is
uniform on the whole challenge space, follows from it; so does HVZK for every
other challenge distribution. In particular, special HVZK survives VCVio's
`SigmaProtocol.restrictChallenges`, which LESS uses to draw challenges from
a fixed-weight subset.

## Main definitions

* `honestCommitResponse σ x w c` — honest commitment and response to `c`.
* `SpecialHVZK σ S` — `honestCommitResponse σ x w c =ᵈ S x c` for valid `(x, w)`.
* `SpecialPredictability S β` — no simulated commitment has probability
  above `β`, whatever the challenge.
* `restrictSimTranscript S encode` — draw `c` uniformly from `C`, then
  simulate at `encode c`.

## Main results

* `restrictChallenges_perfectHVZK`, `restrictChallenges_simCommitPredictability`
  — the restricted protocol has perfect HVZK and commitment predictability
  `β`, given special HVZK and special predictability.
* Special HVZK and special predictability are preserved by `sigmaUnit`,
  `sigmaProd`, `sigmaMap` and `sigmaParallel` (predictability multiplies).
-/

@[expose] public section

open OracleSpec OracleComp
open scoped ENNReal

namespace TorsorSig

variable {Stmt Wit : Type} {rel : Stmt → Wit → Bool}

section defs

variable {Commit PrvState Chal Resp : Type}

/-- The honest commitment and response to a fixed challenge `c`. -/
def honestCommitResponse
    (σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (x : Stmt) (w : Wit) (c : Chal) : ProbComp (Commit × Resp) := do
  let p ← σ.commit x w
  let π ← σ.respond x w p.2 c
  pure (p.1, π)

/-- Special honest-verifier zero-knowledge: for every valid statement–witness
pair and every challenge `c`, the honest commitment and response to `c` are
distributed as `S x c`, which sees only the statement and the challenge. -/
def SpecialHVZK (σ : ChallengeVerifyProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (S : Stmt → Chal → ProbComp (Commit × Resp)) : Prop :=
  ∀ x w, rel x w = true → ∀ c, honestCommitResponse σ x w c =ᵈ S x c

/-- Special commitment predictability: for every statement and every
challenge, no commitment value is simulated with probability above `β`. -/
def SpecialPredictability (S : Stmt → Chal → ProbComp (Commit × Resp)) (β : ℝ≥0∞) : Prop :=
  ∀ x c y, Pr{let t ← S x c}[t.1 = y] ≤ β

/-- The transcript simulator for challenges drawn uniformly from `C` and
encoded by `encode`: draw `c`, then simulate at `encode c`. -/
def restrictSimTranscript {C : Type} [SampleableType C]
    (S : Stmt → Chal → ProbComp (Commit × Resp)) (encode : C → Chal) (x : Stmt) :
    ProbComp (Commit × C × Resp) := do
  let c ← $ᵗ C
  let t ← S x (encode c)
  pure (t.1, c, t.2)

end defs

section restrict

variable {Commit PrvState Chal Resp C : Type} [SampleableType C]
  {σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel}
  {S : Stmt → Chal → ProbComp (Commit × Resp)}

/-- With special HVZK, the protocol restricted to challenges `encode c`, `c`
uniform in `C`, is perfectly HVZK. The honest run draws the commitment before
the challenge; the two draws are independent, so they can be swapped, and the
rest is the special simulator at `encode c`. -/
theorem restrictChallenges_perfectHVZK (h : SpecialHVZK σ.toChallengeVerifyProtocol S)
    (encode : C → Chal) :
    (σ.restrictChallenges encode).PerfectHVZK (restrictSimTranscript S encode) := by
  intro x w hw
  simp only [ChallengeVerifyProtocol.realTranscript_probComp, restrictSimTranscript]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
    (EvalDistEq.bind_right _ fun c => ?_)
  have hc := (h x w hw (encode c)).bind_left fun t => (pure (t.1, c, t.2) : ProbComp _)
  simpa only [honestCommitResponse, bind_assoc, pure_bind, SigmaProtocol.restrictChallenges,
    ChallengeVerifyProtocol.restrictChallenges] using hc

/-- With special predictability `β`, the restricted simulator's commitment has
predictability `β`: the bound holds for each challenge, so for their average. -/
theorem restrictChallenges_simCommitPredictability {β : ℝ≥0∞}
    (h : SpecialPredictability S β) (encode : C → Chal) :
    (σ.restrictChallenges encode).simCommitPredictability (restrictSimTranscript S encode) β := by
  intro x y
  unfold restrictSimTranscript
  refine prEvent_bind_le_of_forall_le _ _ (fun t : Commit × C × Resp => t.1 = y) fun c => ?_
  simpa only [prEvent_norm] using h x (encode c) y

end restrict

/-! ## Preservation by the parallel-repetition constructions -/

section unit

variable [SampleableType Wit]

/-- The special simulator of `sigmaUnit`. -/
def unitSpecialSim (_x : Stmt) (_c : Unit) : ProbComp (Unit × Unit) := pure ((), ())

/-- The trivial protocol has special HVZK. -/
theorem sigmaUnit_specialHVZK :
    SpecialHVZK (sigmaUnit (Stmt := Stmt) (Wit := Wit) (rel := rel)).toChallengeVerifyProtocol
      unitSpecialSim := by
  intro x w _ c
  simp only [honestCommitResponse, sigmaUnit, pure_bind]
  exact EvalDistEq.rfl

/-- The trivial protocol has special predictability `1`. -/
theorem unitSpecialSim_specialPredictability :
    SpecialPredictability (unitSpecialSim (Stmt := Stmt)) 1 :=
  fun _ _ _ => prEvent_le_one _

end unit

section prod

variable {C₁ P₁ Ch₁ R₁ C₂ P₂ Ch₂ R₂ : Type}

/-- The special simulator of `sigmaProd`: the two special simulators, run
independently on the two halves of the challenge. -/
def prodSpecialSim (S₁ : Stmt → Ch₁ → ProbComp (C₁ × R₁))
    (S₂ : Stmt → Ch₂ → ProbComp (C₂ × R₂)) (x : Stmt) (c : Ch₁ × Ch₂) :
    ProbComp ((C₁ × C₂) × (R₁ × R₂)) := do
  let t₁ ← S₁ x c.1
  let t₂ ← S₂ x c.2
  pure ((t₁.1, t₂.1), (t₁.2, t₂.2))

variable [DecidableEq Ch₁]
  {σ₁ : SigmaProtocol ProbComp Stmt Wit C₁ P₁ Ch₁ R₁ rel}
  {σ₂ : SigmaProtocol ProbComp Stmt Wit C₂ P₂ Ch₂ R₂ rel}

/-- Side-by-side composition preserves special HVZK. The second commitment is
independent of the first response, so the honest run is the two honest runs
one after the other. -/
theorem sigmaProd_specialHVZK {S₁ : Stmt → Ch₁ → ProbComp (C₁ × R₁)}
    {S₂ : Stmt → Ch₂ → ProbComp (C₂ × R₂)}
    (h₁ : SpecialHVZK σ₁.toChallengeVerifyProtocol S₁)
    (h₂ : SpecialHVZK σ₂.toChallengeVerifyProtocol S₂) :
    SpecialHVZK (sigmaProd σ₁ σ₂).toChallengeVerifyProtocol (prodSpecialSim S₁ S₂) := by
  intro x w hw c
  have hsplit : honestCommitResponse (sigmaProd σ₁ σ₂).toChallengeVerifyProtocol x w c =ᵈ
      (do
        let t₁ ← honestCommitResponse σ₁.toChallengeVerifyProtocol x w c.1
        let t₂ ← honestCommitResponse σ₂.toChallengeVerifyProtocol x w c.2
        pure ((t₁.1, t₂.1), (t₁.2, t₂.2))) := by
    simp only [honestCommitResponse, sigmaProd, bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine hsplit.trans ?_
  unfold prodSpecialSim
  exact ((h₁ x w hw c.1).bind_left _).trans
    (EvalDistEq.bind_right _ fun _ => (h₂ x w hw c.2).bind_left _)

omit [DecidableEq Ch₁] in
/-- Special predictability bounds multiply under side-by-side composition. -/
theorem prodSpecialSim_specialPredictability {S₁ : Stmt → Ch₁ → ProbComp (C₁ × R₁)}
    {S₂ : Stmt → Ch₂ → ProbComp (C₂ × R₂)} {β₁ β₂ : ℝ≥0∞}
    (h₁ : SpecialPredictability S₁ β₁) (h₂ : SpecialPredictability S₂ β₂) :
    SpecialPredictability (prodSpecialSim S₁ S₂) (β₁ * β₂) := by
  classical
  intro x c y
  unfold prodSpecialSim
  rw [prEvent_bind_eq_mul_of_ite (S₁ x c.1) _ (fun t₁ => t₁.1 = y.1) _ (S₂ x c.2)
    (fun t₂ => t₂.1 = y.2) fun t₁ => by
      by_cases ht : t₁.1 = y.1 <;> simp [ht, prEvent_norm, Prod.ext_iff]]
  exact mul_le_mul' (h₁ x c.1 y.1) (h₂ x c.2 y.2)

end prod

section map

variable {C P Ch R C' P' Ch' R' : Type}

/-- The special simulator of `sigmaMap`: translate the challenge back, simulate,
and rename the result. -/
def mapSpecialSim (eC : C ≃ C') (eCh : Ch ≃ Ch') (eR : R ≃ R')
    (S : Stmt → Ch → ProbComp (C × R)) (x : Stmt) (c : Ch') : ProbComp (C' × R') :=
  (fun t => (eC t.1, eR t.2)) <$> S x (eCh.symm c)

variable {σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel}
  (eC : C ≃ C') (eP : P ≃ P') (eCh : Ch ≃ Ch') (eR : R ≃ R')

/-- Renaming preserves special HVZK. -/
theorem sigmaMap_specialHVZK {S : Stmt → Ch → ProbComp (C × R)}
    (h : SpecialHVZK σ.toChallengeVerifyProtocol S) :
    SpecialHVZK (sigmaMap σ eC eP eCh eR).toChallengeVerifyProtocol
      (mapSpecialSim eC eCh eR S) := by
  intro x w hw c
  have hren : honestCommitResponse (sigmaMap σ eC eP eCh eR).toChallengeVerifyProtocol x w c =ᵈ
      (fun t => (eC t.1, eR t.2)) <$>
        honestCommitResponse σ.toChallengeVerifyProtocol x w (eCh.symm c) := by
    simp only [honestCommitResponse, sigmaMap, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, Equiv.symm_apply_apply]
    exact EvalDistEq.rfl
  exact hren.trans ((h x w hw (eCh.symm c)).map _)

/-- Renaming preserves special predictability. -/
theorem mapSpecialSim_specialPredictability {S : Stmt → Ch → ProbComp (C × R)} {β : ℝ≥0∞}
    (h : SpecialPredictability S β) :
    SpecialPredictability (mapSpecialSim eC eCh eR S) β := by
  intro x c y
  unfold mapSpecialSim
  rw [prEvent_map]
  simpa only [Function.comp_apply, ← Equiv.eq_symm_apply] using h x (eCh.symm c) (eC.symm y)

end map

section parallel

variable [SampleableType Wit] {C P Ch R : Type} [DecidableEq Ch]

/-- The special simulator of `sigmaParallel σ t`: `t` independent runs of the
special simulator `S`, one per coordinate of the challenge. -/
def parallelSpecialSim (S : Stmt → Ch → ProbComp (C × R)) :
    (t : ℕ) → Stmt → (Fin t → Ch) → ProbComp ((Fin t → C) × (Fin t → R))
  | 0 => mapSpecialSim (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      unitSpecialSim
  | t + 1 => mapSpecialSim (Fin.consEquiv fun _ => C) (Fin.consEquiv fun _ => Ch)
      (Fin.consEquiv fun _ => R) (prodSpecialSim S (parallelSpecialSim S t))

variable {σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel}

/-- `t` copies of a protocol with special HVZK have special HVZK. -/
theorem sigmaParallel_specialHVZK {S : Stmt → Ch → ProbComp (C × R)}
    (h : SpecialHVZK σ.toChallengeVerifyProtocol S) (t : ℕ) :
    SpecialHVZK (sigmaParallel σ t).toChallengeVerifyProtocol (parallelSpecialSim S t) := by
  induction t with
  | zero => exact sigmaMap_specialHVZK _ _ _ _ sigmaUnit_specialHVZK
  | succ t ih => exact sigmaMap_specialHVZK _ _ _ _ (sigmaProd_specialHVZK h ih)

omit [DecidableEq Ch] in
/-- `t` copies of a special simulator with predictability `β` have
predictability `β ^ t`. -/
theorem parallelSpecialSim_specialPredictability {S : Stmt → Ch → ProbComp (C × R)}
    {β : ℝ≥0∞} (h : SpecialPredictability S β) (t : ℕ) :
    SpecialPredictability (parallelSpecialSim S t) (β ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact mapSpecialSim_specialPredictability _ _ _ unitSpecialSim_specialPredictability
  | succ t ih =>
    rw [pow_succ']
    exact mapSpecialSim_specialPredictability _ _ _ (prodSpecialSim_specialPredictability h ih)

end parallel

end TorsorSig
