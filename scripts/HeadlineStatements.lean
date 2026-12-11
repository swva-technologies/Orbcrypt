/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import TorsorLib
import TorsorSig
import LESS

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

-- Group-action Σ-protocol and signature (`TorsorSig`, on VCVio).
section Signatures

open OracleSpec OracleComp
open scoped ENNReal

variable (G : Type) [Group G] [SampleableType G]
variable (X : Type) [MulAction G X] [DecidableEq X]

example : (TorsorSig.gaSigma G X).PerfectlyComplete :=
  TorsorSig.gaSigma_perfectlyComplete G X

example : SigmaProtocol.SpeciallySound (TorsorSig.gaSigma G X) :=
  TorsorSig.gaSigma_speciallySound G X

example : (TorsorSig.gaSigma G X).PerfectHVZK (TorsorSig.gaSimTranscript G X) :=
  TorsorSig.gaSigma_perfectHVZK G X

example [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k) :
    (TorsorSig.gaSigma G X).simCommitPredictability (TorsorSig.gaSimTranscript G X)
      ((k : ℝ≥0∞) / Fintype.card G) :=
  TorsorSig.gaSigma_simCommitPredictability G X k hk

example [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (TorsorSig.gaSignature G X base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (TorsorSig.gaGenerable G X base)
          (FiatShamir.cmaReduction (TorsorSig.sigmaParallel (TorsorSig.gaSigma G X) t)
            (TorsorSig.gaGenerable G X base) M
            (TorsorSig.parallelSimTranscript (TorsorSig.gaSimTranscript G X) t) adv qH)}[
        b = true] :=
  TorsorSig.gaSignature_euf_cma_bound G X k hk base M t adv qS qH hQ

end Signatures

-- Parallel repetition of an arbitrary Σ-protocol preserves all four properties.
section Parallel

open OracleSpec OracleComp
open scoped ENNReal

variable {Stmt Wit C P Ch R : Type} {rel : Stmt → Wit → Bool} [SampleableType Wit]
  [DecidableEq Ch] {σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel}

example (h : σ.PerfectlyComplete) (t : ℕ) : (TorsorSig.sigmaParallel σ t).PerfectlyComplete :=
  TorsorSig.sigmaParallel_perfectlyComplete h t

example (h : SigmaProtocol.SpeciallySound σ) (t : ℕ) :
    SigmaProtocol.SpeciallySound (TorsorSig.sigmaParallel σ t) :=
  TorsorSig.sigmaParallel_speciallySound h t

example [SampleableType Ch] {S : Stmt → ProbComp (C × Ch × R)} (h : σ.PerfectHVZK S) (t : ℕ) :
    (TorsorSig.sigmaParallel σ t).PerfectHVZK (TorsorSig.parallelSimTranscript S t) :=
  TorsorSig.sigmaParallel_perfectHVZK h t

example {S : Stmt → ProbComp (C × Ch × R)} {β : ℝ≥0∞} (h : σ.simCommitPredictability S β)
    (t : ℕ) :
    (TorsorSig.sigmaParallel σ t).simCommitPredictability
      (TorsorSig.parallelSimTranscript S t) (β ^ t) :=
  TorsorSig.sigmaParallel_simCommitPredictability h t

end Parallel

-- Special HVZK, restricted challenges, and the fixed-weight (LESS-style) signature.
section FixedWeight

open OracleSpec OracleComp
open scoped ENNReal

example {Stmt Wit Commit PrvState Chal Resp C : Type} {rel : Stmt → Wit → Bool}
    [SampleableType C] {σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel}
    {S : Stmt → Chal → ProbComp (Commit × Resp)}
    (h : TorsorSig.SpecialHVZK σ.toChallengeVerifyProtocol S) (encode : C → Chal) :
    (σ.restrictChallenges encode).PerfectHVZK (TorsorSig.restrictSimTranscript S encode) :=
  TorsorSig.restrictChallenges_perfectHVZK h encode

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X] :
    TorsorSig.SpecialHVZK (TorsorSig.gaSigma G X).toChallengeVerifyProtocol
      (TorsorSig.gaSpecialSim G X) :=
  TorsorSig.gaSigma_specialHVZK G X

example (t w : ℕ) : Fintype.card (TorsorSig.FixedWeight t w) = t.choose w :=
  TorsorSig.FixedWeight.card

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (TorsorSig.gaSignatureFixedWeight G X base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := TorsorSig.FixedWeight t w) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := TorsorSig.FixedWeight t w) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (TorsorSig.gaGenerable G X base)
          (FiatShamir.cmaReduction
            ((TorsorSig.sigmaParallel (TorsorSig.gaSigma G X) t).restrictChallenges
              (TorsorSig.FixedWeight.toBits (t := t) (w := w)))
            (TorsorSig.gaGenerable G X base) M
            (TorsorSig.restrictSimTranscript
              (TorsorSig.parallelSpecialSim (TorsorSig.gaSpecialSim G X) t)
              (TorsorSig.FixedWeight.toBits (t := t) (w := w)))
            adv qH)}[b = true] :=
  TorsorSig.gaSignatureFixedWeight_euf_cma_bound G X k hk base M t w adv qS qH hQ

end FixedWeight

section MultiKey

open OracleSpec OracleComp
open scoped ENNReal

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] : SigmaProtocol.SpeciallySound (TorsorSig.mkSigma G X s) :=
  TorsorSig.mkSigma_speciallySound G X s

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] :
    (TorsorSig.sigmaRelabel (TorsorSig.mkSigma G X s) (TorsorSig.mkHonest G X s)).PerfectlyComplete :=
  TorsorSig.mkSigma_perfectlyComplete G X s

example (t w n : ℕ) : Fintype.card (TorsorSig.SparseChallenge t w n) = t.choose w * n ^ w :=
  TorsorSig.SparseChallenge.card

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] [Fact (1 < s)]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (TorsorSig.mkSignature G X s base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Fin s) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((s : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (TorsorSig.mkGenerable G X s base)
          (FiatShamir.cmaReduction (TorsorSig.sigmaParallel (TorsorSig.mkSigma G X s) t)
            (TorsorSig.mkGenerable G X s base) M
            (TorsorSig.restrictSimTranscript
              (TorsorSig.parallelSpecialSim (TorsorSig.mkSpecialSim G X s) t) id)
            adv qH)}[b = true] :=
  TorsorSig.mkSignature_euf_cma_bound G X s k hk base M t adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (n : ℕ) [NeZero n]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (TorsorSig.mkSignatureSparse G X n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := TorsorSig.SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := TorsorSig.SparseChallenge t w n) M)
          adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (TorsorSig.mkGenerable G X (n + 1) base)
          (FiatShamir.cmaReduction
            ((TorsorSig.sigmaParallel (TorsorSig.mkSigma G X (n + 1)) t).restrictChallenges
              (TorsorSig.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            (TorsorSig.mkGenerable G X (n + 1) base) M
            (TorsorSig.restrictSimTranscript
              (TorsorSig.parallelSpecialSim (TorsorSig.mkSpecialSim G X (n + 1)) t)
              (TorsorSig.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            adv qH)}[b = true] :=
  TorsorSig.mkSignatureSparse_euf_cma_bound G X n k hk base M t w adv qS qH hQ

end MultiKey

section MultiTarget

open OracleSpec OracleComp
open scoped ENNReal

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] [Fact (1 < s)] (base : ProbComp X)
    (adv : (Fin s → X) → ProbComp (Fin s → G)) :
    Pr{let r ← hardRelationExperiment (TorsorSig.mkGenerable G X s base) adv}[r = true] ≤
      2 * Pr{let r ← (hardRelationExperiment (TorsorSig.gaGenerable G X base)
        (TorsorSig.mkSelfReduction G X s adv))}[r = true] :=
  TorsorSig.mkSelfReduction_bound G X s base adv

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] [Fact (1 < s)]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (TorsorSig.mkSignature G X s base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Fin s) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((s : ℝ≥0∞) ^ t)⁻¹) ≤
      2 * Pr{let b ← (hardRelationExperiment (TorsorSig.gaGenerable G X base)
          (TorsorSig.mkSelfReduction G X s
            (FiatShamir.cmaReduction (TorsorSig.sigmaParallel (TorsorSig.mkSigma G X s) t)
              (TorsorSig.mkGenerable G X s base) M
              (TorsorSig.restrictSimTranscript
                (TorsorSig.parallelSpecialSim (TorsorSig.mkSpecialSim G X s) t) id)
              adv qH)))}[b = true] :=
  TorsorSig.mkSignature_euf_cma_twoKey_bound G X s k hk base M t adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (n : ℕ) [NeZero n]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (TorsorSig.mkSignatureSparse G X n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := TorsorSig.SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := TorsorSig.SparseChallenge t w n) M)
          adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      2 * Pr{let b ← (hardRelationExperiment (TorsorSig.gaGenerable G X base)
          (TorsorSig.mkSelfReduction G X (n + 1)
            (FiatShamir.cmaReduction
              ((TorsorSig.sigmaParallel (TorsorSig.mkSigma G X (n + 1)) t).restrictChallenges
                (TorsorSig.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              (TorsorSig.mkGenerable G X (n + 1) base) M
              (TorsorSig.restrictSimTranscript
                (TorsorSig.parallelSpecialSim (TorsorSig.mkSpecialSim G X (n + 1)) t)
                (TorsorSig.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              adv qH)))}[b = true] :=
  TorsorSig.mkSignatureSparse_euf_cma_twoKey_bound G X n k hk base M t w adv qS qH hQ

end MultiTarget

section Canonical

open OracleSpec OracleComp SigmaProtocol
open scoped ENNReal

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : TorsorLib.CanonicalForm H X) :
    SpeciallySound (TorsorSig.canonSigma G X cf) :=
  TorsorSig.canonSigma_speciallySound G X cf

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : TorsorLib.CanonicalForm H X) :
    (TorsorSig.canonSigma G X cf).PerfectHVZK (TorsorSig.canonSimTranscript G X cf) :=
  TorsorSig.canonSigma_perfectHVZK G X cf

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : TorsorLib.CanonicalForm H X)
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (TorsorSig.canonSignature G X cf base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (TorsorSig.canonGenerable G X cf base)
          (FiatShamir.cmaReduction (TorsorSig.sigmaParallel (TorsorSig.canonSigma G X cf) t)
            (TorsorSig.canonGenerable G X cf base) M
            (TorsorSig.parallelSimTranscript (TorsorSig.canonSimTranscript G X cf) t)
            adv qH)}[b = true] :=
  TorsorSig.canonSignature_euf_cma_bound G X cf k hk base M t adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : TorsorLib.CanonicalForm H X)
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary
      (TorsorSig.canonSignatureFixedWeight G X cf base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := TorsorSig.FixedWeight t w) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := TorsorSig.FixedWeight t w) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (TorsorSig.canonGenerable G X cf base)
          (FiatShamir.cmaReduction
            ((TorsorSig.sigmaParallel (TorsorSig.canonSigma G X cf) t).restrictChallenges
              (TorsorSig.FixedWeight.toBits (t := t) (w := w)))
            (TorsorSig.canonGenerable G X cf base) M
            (TorsorSig.restrictSimTranscript
              (TorsorSig.parallelSpecialSim (TorsorSig.canonSpecialSim G X cf) t)
              (TorsorSig.FixedWeight.toBits (t := t) (w := w)))
            adv qH)}[b = true] :=
  TorsorSig.canonSignatureFixedWeight_euf_cma_bound G X cf k hk base M t w adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : TorsorLib.CanonicalForm H X) (s : ℕ) [NeZero s] :
    SpeciallySound (TorsorSig.mkCanonSigma G X cf s) :=
  TorsorSig.mkCanonSigma_speciallySound G X cf s

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : TorsorLib.CanonicalForm H X) (n : ℕ) [NeZero n]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary
      (TorsorSig.mkCanonSignatureSparse G X cf n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := TorsorSig.SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := TorsorSig.SparseChallenge t w n)
            M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (TorsorSig.mkCanonGenerable G X cf (n + 1) base)
          (FiatShamir.cmaReduction
            ((TorsorSig.sigmaParallel (TorsorSig.mkCanonSigma G X cf (n + 1)) t
              ).restrictChallenges (TorsorSig.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            (TorsorSig.mkCanonGenerable G X cf (n + 1) base) M
            (TorsorSig.restrictSimTranscript
              (TorsorSig.parallelSpecialSim (TorsorSig.mkCanonSpecialSim G X cf (n + 1)) t)
              (TorsorSig.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            adv qH)}[b = true] :=
  TorsorSig.mkCanonSignatureSparse_euf_cma_bound G X cf n k hk base M t w adv qS qH hQ

end Canonical

section LESSInstance

example (F : Type) [Field F] {k n : ℕ} {R R' : Matrix (Fin k) (Fin n) F}
    (hR : LESS.IsRREF R) (hR' : LESS.IsRREF R') (h : LESS.rowSpace R = LESS.rowSpace R') :
    R = R' := by
  obtain ⟨p, hp⟩ := hR
  obtain ⟨p', hp'⟩ := hR'
  exact hp.eq_of_rowSpace_eq hp' h

example (F : Type) [Field F] (k n : ℕ) (V : Submodule F (Fin n → F))
    (hV : Module.finrank F V = k) :
    ∃ R : Matrix (Fin k) (Fin n) F, ∃ p, LESS.IsRREFWith R p ∧ LESS.rowSpace R = V :=
  LESS.exists_isRREFWith_rowSpace_eq V hV

example (F : Type) [Field F] (k n : ℕ) (M : LESS.FullRank F k n) :
    LESS.IsRREF ((LESS.rrefCanonicalForm : TorsorLib.CanonicalForm (GL (Fin k) F)
      (LESS.FullRank F k n)).canon M).1 :=
  LESS.isRREF_rref M

example (F : Type) [Field F] [DecidableEq F] (k n : ℕ) (M : LESS.FullRank F k n) :
    M.gaussJordan = LESS.rref M :=
  LESS.FullRank.gaussJordan_eq_rref M

example (F : Type) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ)
    (cf : TorsorLib.CanonicalForm (GL (Fin k) F) (LESS.FullRank F k n))
    {M₀ M₁ : LESS.FullRank F k n} {g : LESS.Monomial (Fin n) F}
    (h : TorsorSig.canonRel (LESS.Monomial (Fin n) F) (LESS.FullRank F k n) cf
      (M₀, M₁) g = true) :
    TorsorLib.AreMonomialEquivalentLinear (LESS.rowSpace M₀.1) (LESS.rowSpace M₁.1) :=
  LESS.areMonomialEquivalentLinear_of_canonRel F k n cf h

example (F : Type) [Field F] [DecidableEq F] (k n : ℕ)
    (cf : TorsorLib.CanonicalForm (GL (Fin k) F) (LESS.FullRank F k n))
    {M₀ M₁ : LESS.FullRank F k n} :
    (∃ g, TorsorSig.canonRel (LESS.Monomial (Fin n) F) (LESS.FullRank F k n) cf
      (M₀, M₁) g = true) ↔
      TorsorLib.AreMonomialEquivalentLinear (LESS.rowSpace M₀.1) (LESS.rowSpace M₁.1) :=
  LESS.exists_canonRel_iff_areMonomialEquivalentLinear F k n cf

example (F : Type) [Field F] [DecidableEq F] (k n : ℕ)
    (cf : TorsorLib.CanonicalForm (GL (Fin k) F) (LESS.FullRank F k n))
    (s : ℕ) [NeZero s] (Ms : Fin s → LESS.FullRank F k n) :
    (∃ gs, TorsorSig.mkCanonCollision (LESS.Monomial (Fin n) F) (LESS.FullRank F k n) cf s
      Ms gs = true) ↔
      ∃ i j : Fin s, i ≠ j ∧
        TorsorLib.AreMonomialEquivalentLinear (LESS.rowSpace (Ms i).1) (LESS.rowSpace (Ms j).1) :=
  LESS.exists_mkCanonCollision_iff F k n cf s Ms

end LESSInstance
