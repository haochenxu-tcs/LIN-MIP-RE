import Statement
import FiniteGame
import AddressSize

/-!
# Section 10.4

The only input of the language-level implication below is the sparse
lower inclusion from Section 9. There is no zero-knowledge assumption.
The source games need no simulator and no prescribed strategy.
-/
noncomputable section
namespace PZK
open LinearTest.Game Blocks
open scoped Classical

/-- The source guarantee needed from Section 9, after the change of row
distribution. D and K in Sharp may depend on the language. -/
def SparseLower : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ L ∈ RE, ∃ F : Family,
    Uniform F ∧ (∀ x, ArityFour (F x)) ∧ Sharp F ∧
    (∀ x, L x → attained (F x)) ∧ (∀ x, ¬ L x → value (F x) ≤ s)

def transform (F : Family) (h : ∀ x, ArityFour (F x)) : Family :=
  fun x => game (F x) (h x)

/-- A single uniform program operates on the entire family. Enumerating
the row tapes needs only a linear number of table entries under (195). -/
theorem program {F : Family} (u : Uniform F) (h : ∀ x, ArityFour (F x)) (b : Sharp (transform F h)) :
    Nonempty (Indexed (transform F h)) := by
  let S := fun x => descriptorSampler (F x)
  let d := fun x => Classical.choice (descriptor_sameDraw (F x) (h x))
  obtain ⟨C,hC⟩ := b.polynomial
  exact ⟨⟨F,u,h,plans,S,fun x => descriptor_compiled (F x) (h x),
    ⟨C,1,fun x => by rw [pow_one]; exact hC x⟩,d,fun x =>
      Classical.choice (public_names (S x) _ (d x) (game_surj (F x) (h x))
        (game_covered (F x) (h x)))⟩⟩

theorem transformed_sound {s C : ℝ} (hC : 1 ≤ C)
    {G U : LCS} (loss : 1 - value G ≤ C * (1 - value U)) (no : value G ≤ s) :
    value U ≤ 1 - (1 - s) / C := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  rw [le_sub_comm,div_le_iff₀' hc]
  exact (sub_le_sub_left no 1).trans loss

theorem threshold {s C : ℝ} (hs : 0 < s) (ht : s < 1) (hc : 1 ≤ C) :
    0 < 1 - (1-s)/C ∧ 1 - (1-s)/C < 1 := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith)),
    sub_lt_self _ (div_pos (sub_pos.mpr ht) hp)⟩

/-- No hypothesis about RE is needed for the transformation itself. -/
theorem promote_output {s C : ℝ} (hc : 1 ≤ C)
    (loss : ∀ G (h : ArityFour G), 1 - value G ≤ C * (1 - value (game G h)))
    {L : Language} {F : Family} (u : Uniform F) (h : ∀ x, ArityFour (F x)) (b : Sharp (transform F h))
    (hy : ∀ x, L x → attained (F x)) (hn : ∀ x, ¬ L x → value (F x) ≤ s) :
    Precise (1 - (1-s)/C) L := by
  let U := transform F h
  have w : OneFour U := fun x => game_arity (F x) (h x)
  have hw : ∀ x, ArityFour (U x) := fun x r => by rcases w x r with he | he <;> omega
  obtain ⟨P⟩ := program u h b
  let V : Verifier U := .indexed P w
  have hfull : Full U := fun x => ⟨game_surj (F x) (h x),game_covered (F x) (h x)⟩
  have B : Sharp U := b
  refine ⟨U,V,hw,Simulator.three,w,hfull,clocked V,⟨?_,?_⟩,?_,B.size⟩
  · intro x hx
    obtain ⟨T,ht,he⟩ := lemma_10_5 (F x) (h x) (hy x hx)
    exact ⟨T,ht,Simulator.three_exact V hw x (shape (F x) (h x)) T he⟩
  · exact fun x hx => transformed_sound hc (loss _ (h x)) (hn x hx)
  · obtain ⟨D,hD⟩ := B.length
    refine ⟨D,fun x hx => ?_⟩
    exact (Nat.cast_le.mpr (max_le (V.question_bound x) (le_max_right _ _))).trans (hD x hx)

/-- Transfer both quantitative guarantees using the same source family. -/
theorem promote {s C : ℝ} (hc : 1 ≤ C)
    (loss : ∀ G (h : ArityFour G), 1 - value G ≤ C * (1 - value (game G h)))
    {L : Language} {F : Family} (u : Uniform F) (h : ∀ x, ArityFour (F x)) (b : Sharp F)
    (hy : ∀ x, L x → attained (F x)) (hn : ∀ x, ¬ L x → value (F x) ≤ s) :
    Precise (1 - (1-s)/C) L :=
  promote_output hc loss u h (b.transform h) hy hn

/-- The complete implication, conditional on the earlier sparse construction. -/
theorem theorem_10_1_of_sparse_lower (source : SparseLower) : Theorem10_1 := by
  obtain ⟨s,hs,ht,hl⟩ := source
  obtain ⟨C,hc,loss⟩ := loss_bound
  obtain ⟨pos,lt⟩ := threshold hs ht hc
  apply of_precise pos lt
  intro L hL
  obtain ⟨F,u,h,b,hy,hn⟩ := hl L hL
  exact promote hc loss u h b hy hn

end PZK
