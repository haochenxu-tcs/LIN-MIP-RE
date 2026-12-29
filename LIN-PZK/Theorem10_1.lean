import PerTape
import EffectiveClass

/-!
# Theorem 10.1 of LIN-Optimal-PZK

The class allows the direct, indexed and typed arithmetic programs.
The sharper conclusion supplies an actual typed program per language.
The only numerical restriction in the logarithmic class concerns the
two questions. The stronger bound on randomness is a conclusion.

The parameter choice and gap are both outside the quantifier on languages.
-/
noncomputable section
namespace PZK.Compiled
open LinearTest Game Input.Index
open scoped Classical BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
set_option Elab.async false

/-- A correct physical implementation of the two-prover test. The simulator
is the algorithm `V.simulate` on the same public names. -/
structure Uniform (V : Program) : Prop where
  time : V.Clocked
  tapes : V.EveryTape
  names : V.Interface
  round : V.OneRound
  width : ∀ x, ArityFour (V.game x)

theorem Program.uniform (V : Program) : Uniform V :=
  ⟨V.clocked,V.everyTape,V.interface,V.oneRound,V.source.arity⟩

def Logarithmic (V : Program) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
    (V.questions x : ℝ) ≤ K * bits (x.length + 2)

/-- Finite programs using the typed arithmetic and scan routines. -/
def RegisterClass (s : ℝ) : Set Language :=
  {L | ∃ V : Program, Uniform V ∧ V.Wins s L ∧ Logarithmic V}

/-- The union is over allowed forms of implementation. In particular,
verifiers with general clocked stack machines and general classical
simulators are allowed independently of the construction of the lower bound. -/
def PZKLog (s : ℝ) : Set Language := PZK.PZKLog s ∪ RegisterClass s

/-- All lengths refer to public binary identifiers or the actual fair
tape. Full support means the list sizes below are the support sizes. -/
def Precise (s : ℝ) (L : Language) : Prop :=
  ∃ V : Program, Uniform V ∧ OneFour V.game ∧ Full V.game ∧ V.Wins s L ∧
    (∃ D : ℝ, ∀ x : Word, 2 ≤ x.length →
      (max (max (V.aliceBits x) (V.bobBits x)) (V.randomness x) : ℕ)
        ≤ sharp x.length + D) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
      ((V.game x).rows : ℝ) ≤ K * scale x.length ∧
      ((V.game x).vars : ℝ) ≤ K * scale x.length)

def Theorem10_1 : Prop :=
  ∃ s' : ℝ, 0 < s' ∧ s' < 1 ∧ PZKLog s' = RE ∧
    ∀ L ∈ RE, Precise s' L

theorem precise_of_wins {V : Program} {L : Language} {s : ℝ} (h : V.Wins s L) :
    Precise s L :=
  ⟨V,V.uniform,V.source.oneFour,V.source.full,h,V.lengths,V.source.size.size⟩

theorem precise_in_register {s : ℝ} {L : Language} (h : Precise s L) :
    L ∈ RegisterClass s := by
  obtain ⟨V,hu,_,_,hw,_,_⟩ := h
  exact ⟨V,hu,hw,V.log_questions⟩

/-- Equations (197) and (198), lower inclusion. This proof invokes both
the indexed soundness proof and the finite-dimensional construction. -/
theorem sharp_lower :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ L ∈ RE, Precise s L := by
  obtain ⟨P⟩ := Parameters.exists_params
  obtain ⟨s,hp,hs,h⟩ := all_codes P
  refine ⟨s,hp,hs,fun L hL => ?_⟩
  rw [← languages] at hL
  obtain ⟨c,rfl⟩ := hL
  exact precise_of_wins (h c)

theorem register_upper {s : ℝ} (hs : s < 1) : RegisterClass s ⊆ RE := by
  rintro L ⟨V,_,hw,_⟩
  exact V.upper hs hw

theorem upper {s : ℝ} (hs : s < 1) : PZKLog s ⊆ RE :=
  Set.union_subset (PZK.upper hs) (register_upper hs)

/-- Theorem 10.1. No game, complexity bound or reduction is a premise. -/
theorem theorem_10_1 : Theorem10_1 := by
  obtain ⟨s,hp,hs,h⟩ := sharp_lower
  exact ⟨s,hp,hs,Set.Subset.antisymm (upper hs)
    (fun L hL => Or.inr (precise_in_register (h L hL))),h⟩

/-- The same threshold works for any choice of additional verifier
implementations whose games are effective up to a change of names.
No time, bandwidth or simulation hypothesis is needed for their upper bound. -/
theorem every_model :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (∀ L ∈ RE, Precise s L) ∧
      ∀ K : Set Language, {L | Precise s L} ⊆ K →
        K ⊆ EffectiveClass s ∪ RegisterClass s → K = RE := by
  obtain ⟨s,hp,hs,_,h⟩ := theorem_10_1
  refine ⟨s,hp,hs,h,fun _ hlo hhi => Set.Subset.antisymm ?_ (fun L hL => hlo (h L hL))⟩
  exact hhi.trans (Set.union_subset (effective_upper hs) (register_upper hs))

end PZK.Compiled
