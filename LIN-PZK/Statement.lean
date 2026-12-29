import DriverScan
import Run
import SharpTransfer

/-!
# Theorem 10.1 as a proposition

All finite dimensions, states, POVMs, row arities and the rejection
predicate are those of LinearTest.Game. In particular the existential
in the yes case is attainment; the no case bounds the supremum.
-/
noncomputable section
namespace PZK
open LinearTest.Game

def RE : Set Language := {L | REPred L}

/-- A direct verifier already carries finite-control stack clocks in
`Uniform`. In the indexed model also require a polynomial budget for the
entire binary evaluation and all scans of the compact identifiers. -/
def Clocked {F : Family} (V : Verifier F) : Prop :=
  match V with
  | .direct _ _ => ∃ C D, ∀ x, (F x).tape ≤ LinearTest.PolyStack.budget C D x
  | .indexed I _ => ∃ (P : Binary.Program) (C D : ℕ), P.Correct I.sampler ∧
      ∀ x, P.time x ≤ C*(x.length+1)^D

theorem clocked {F : Family} (V : Verifier F) : Clocked V := by
  cases V with
  | direct u => exact u.tape_bound
  | indexed I => exact Binary.indexed_time I

/-- One fixed program S works for the entire language. For each member
there is one perfect strategy whose Born law matches the simulator on
the Cartesian product of the two question alphabets. -/
def Recognizes {F : Family} (V : Verifier F) (h : ∀ x, ArityFour (F x))
    (S : Simulator) (s : ℝ) (L : Language) : Prop :=
  (∀ x, L x → ∃ T : Strategy (F x), score T = 1 ∧ Exact T (S.answer V h x)) ∧
  (∀ x, ¬ L x → value (F x) ≤ s)

/-- The class in (197). No logarithmic randomness restriction in this definition. -/
def PZKLog (s : ℝ) : Set Language :=
  {L | ∃ (F : Family) (V : Verifier F) (h : ∀ x, ArityFour (F x)) (S : Simulator),
    Clocked V ∧ Recognizes V h S s L ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
      (V.questions x : ℝ) ≤ K * bits (x.length + 2)}

/-- Every name listed is in the corresponding marginal support. -/
def Full (F : Family) : Prop :=
  ∀ x, Function.Surjective (F x).draw ∧ ∀ u, ∃ r i, (F x).port r i = u

/-- The more precise statement after (197). Numeric bounds refer to
the bits actually transmitted, including an allowance of two coins for
selecting the incident variable. With Full, the list lengths are precisely
the cardinalities of the two supports. Alice's answer has arity many
bits, Bob's answer has type Bool. -/
def Precise (s : ℝ) (L : Language) : Prop :=
  ∃ (F : Family) (V : Verifier F) (h : ∀ x, ArityFour (F x)) (S : Simulator),
    OneFour F ∧ Full F ∧ Clocked V ∧ Recognizes V h S s L ∧
    (∃ D : ℝ, ∀ x : Word, 2 ≤ x.length →
      (max (V.questions x) ((F x).tape + 2) : ℕ) ≤ sharp x.length + D) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
      ((F x).rows : ℝ) ≤ K * scale x.length ∧ ((F x).vars : ℝ) ≤ K * scale x.length)

/-- Target only. A definition of a proposition supplies no proof of it. -/
def Theorem10_1 : Prop :=
  ∃ s' : ℝ, 0 < s' ∧ s' < 1 ∧ PZKLog s' = RE ∧
    ∀ L ∈ RE, Precise s' L

/-- The upper inclusion is unconditional for every s < 1. -/
theorem upper {s : ℝ} (hs : s < 1) : PZKLog s ⊆ RE := by
  rintro L ⟨F,V,h,S,_,⟨hy,hn⟩,_⟩
  apply V.upper hs _ hn
  intro x hx
  obtain ⟨T,hw,_⟩ := hy x hx
  exact ⟨T,hw⟩

theorem precise_in_class {s : ℝ} {L : Language} (p : Precise s L) : L ∈ PZKLog s := by
  obtain ⟨F,V,h,S,_,_,hc,hr,⟨D,hD⟩,_⟩ := p
  refine ⟨F,V,h,S,hc,hr,1 + |D|,by positivity,fun x hx => ?_⟩
  have hn : 1 ≤ bits (x.length+2) := bits_one (by omega)
  have hl := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (bits_one hx)
  have hb : bits x.length ≤ bits (x.length+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < x.length))
      (by exact_mod_cast (by omega : x.length ≤ x.length+2))
  refine (Nat.cast_le.mpr (le_max_left _ _)).trans ((hD x hx).trans ?_)
  rw [add_mul,one_mul]
  exact add_le_add ((sub_le_self _ hl).trans hb)
    ((le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg D) hn))

/-- It suffices to give the sharp lower inclusion with an absolute threshold. -/
theorem of_precise {s : ℝ} (hp : 0 < s) (hs : s < 1) (h : ∀ L ∈ RE, Precise s L) :
    Theorem10_1 :=
  ⟨s,hp,hs,Set.Subset.antisymm (upper hs) (fun L hl => precise_in_class (h L hl)),h⟩

end PZK
