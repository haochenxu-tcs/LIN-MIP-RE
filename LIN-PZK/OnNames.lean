import Physical
import TapeOnly
import EffectiveClass

/-!
# The same program, strategy and threshold in all conclusions

The numerical version states sampling, grading and exact simulation with
one fixed program. It records the bits actually needed for both indices
and the two coins used to choose a port. No inverse indexing function is
an argument of any program routine.
-/
noncomputable section
namespace PZK
open LinearTest LinearTest.Game Blocks Simulation
open scoped BigOperators

def OnNames (s : ℝ) (L : Language) : Prop :=
  ∃ (F : Family) (I : Indexed F) (P : Binary.Program) (w : OneFour F)
    (h : ∀ x, ArityFour (F x)),
    Full F ∧ Sharp F ∧ P.Correct I.sampler ∧
    (∃ C D : ℕ, ∀ x, P.time x ≤ C * (x.length+1)^D) ∧
    (∀ x, P.bits x = (F x).tape) ∧
    (∀ x (t : Sampling.Tape (I.sampler x).tape) (f : ℕ × ℕ → ℝ),
      (𝔼 a, f (P.ask x (Flat.bitsEquiv _ t).val a)) =
      (𝔼 i, f (((I.public x).row (Runtime.sampled I x t)).val,
         ((I.public x).col ((F x).port (Runtime.sampled I x t) i)).val))) ∧
    (∀ x r i (a : Answer (F x) r) b,
      P.grade x ((I.public x).row r).val i.val (List.ofFn a) b =
      accepts (G := F x) r i a b) ∧
    (∀ x, L x → ∃ T : Strategy (F x), score T = 1 ∧
      Exact T (Simulator.three.answer (.indexed I w) h x) ∧
      ∀ r u a b, born T.state (T.alice r) (T.bob u) a b =
        𝔼 c : Coins, if P.simulate x ((I.public x).row r).val ((I.public x).col u).val c =
          (List.ofFn a,b) then (1:ℝ) else 0) ∧
    (∀ x, ¬ L x → value (F x) ≤ s)

theorem OnNames.precise {s : ℝ} {L : Language} (hL : OnNames s L) : Precise s L := by
  obtain ⟨F,I,P,w,h,hfull,b,hc,⟨C,D,ht⟩,_,_,_,hy,hn⟩ := hL
  let V : Verifier F := .indexed I w
  refine ⟨F,V,h,Simulator.three,w,hfull,⟨P,C,D,hc,ht⟩,⟨?_,hn⟩,?_,b.size⟩
  · intro x hx
    obtain ⟨T,hT,he,_⟩ := hy x hx
    exact ⟨T,hT,he⟩
  · obtain ⟨K,hK⟩ := b.length
    exact ⟨K,fun x hx => (Nat.cast_le.mpr (max_le (V.question_bound x)
      (le_max_right _ _))).trans (hK x hx)⟩

/-- Conditional lower inclusion with a fixed explicit loss multiplier. -/
theorem on_names {s : ℝ} {L : Language} {G : Family} (u : Uniform G)
    (a : ∀ x, ArityFour (G x)) (b : ShortTape G)
    (hy : ∀ x, L x → attained (G x)) (hn : ∀ x, ¬ L x → value (G x) ≤ s) :
    OnNames (1 - (1-s)/(256 * Branches.C₀)) L := by
  let F := transform G a
  have bound : Sharp F := b.output a
  obtain ⟨I⟩ := program u a bound
  obtain ⟨P,C,D,hc,ht⟩ := Binary.indexed_time I
  have w : OneFour F := fun x => game_arity _ (a x)
  have h : ∀ x, ArityFour (F x) := fun x r => by rcases w x r with hw | hw <;> omega
  have full : Full F := fun x => ⟨game_surj _ (a x), game_covered _ (a x)⟩
  refine ⟨F,I,P,w,h,full,bound,hc,⟨C,D,ht⟩,fun x => (hc.tape x).trans (I.public x).tape,
    Binary.Program.ask_correct I hc, Binary.Program.grade_correct I hc,?_,?_⟩
  · intro x hx
    obtain ⟨T,hT,he⟩ := lemma_10_5 _ (a x) (hy x hx)
    have hm := Simulator.three_exact (.indexed I w) h x (shape _ (a x)) T he
    exact ⟨T,hT,hm,physical_law I hc w h x T hm⟩
  · exact fun x hx => transformed_sound recovery_constant
      (value_recovery _ (a x) (recover_strategy _ (a x))) (hn x hx)

/-- All language-level obligations downstream of the short-tape source.
The source is an explicit hypothesis throughout. -/
theorem public_result (source : ShortTapeLower) :
    ∃ s' : ℝ, 0 < s' ∧ s' < 1 ∧ PZKLog s' = RE ∧
      ∀ L ∈ RE, OnNames s' L ∧ Precise s' L := by
  obtain ⟨s,hpos,hs,h⟩ := source
  obtain ⟨p,t⟩ := threshold hpos hs recovery_constant
  have out : ∀ L ∈ RE, OnNames (1 - (1-s)/(256 * Branches.C₀)) L := by
    intro L hL
    obtain ⟨G,u,a,b,hy,hn⟩ := h L hL
    exact on_names u a b hy hn
  exact ⟨_,p,t,Set.Subset.antisymm (upper t) (fun L hL => precise_in_class (out L hL).precise),
    fun L hL => ⟨out L hL,(out L hL).precise⟩⟩

end PZK
