import Resources

/-!
# Transfer of the sharp bounds through the block transformation

This step starts with the game after the row probabilities have already
been rounded. The question lengths grow by at most eight bits and total
randomness by ten, uniformly over inputs of every length.
-/

namespace PZK
open LinearTest.Game Blocks

theorem supp_le_rows (G : LCS) : supp G ≤ G.rows := by
  have h := Fintype.card_le_of_injective (fun r : Support G => r.val) Subtype.val_injective
  exact h.trans_eq (Fintype.card_fin _)

theorem transform_cost (G : LCS) (h : ArityFour G) :
    cost (game G h) ≤ cost G + 10 := by
  obtain ⟨_,_,hq,ht⟩ := block_bounds G h
  have ha : Nat.clog 2 (supp G) ≤ qA G := Nat.clog_mono_right _ (supp_le_rows G)
  have hb : qA G ≤ question G := le_max_left _ _
  unfold cost
  rw [ht]
  omega

namespace Sharp
variable {F : Family}

theorem transform (u : Sharp F) (h : ∀ x, ArityFour (F x)) :
    Sharp (fun x => Blocks.game (F x) (h x)) := by
  obtain ⟨D,hD⟩ := u.length
  obtain ⟨K,hK,hsize⟩ := u.size
  constructor
  · refine ⟨D+10,fun x hx => ?_⟩
    have hi : (cost (game (F x) (h x)) : ℝ) ≤ cost (F x) + (10 : ℝ) := by
      exact_mod_cast transform_cost (F x) (h x)
    exact hi.trans ((add_le_add (hD x hx) le_rfl).trans_eq (add_assoc _ _ _))
  · refine ⟨256*K, by positivity, fun x hx => ?_⟩
    obtain ⟨hr,hv,_⟩ := block_bounds (F x) (h x)
    have hs : (supp (F x) : ℝ) ≤ K * scale x.length :=
      (Nat.cast_le.mpr (supp_le_rows (F x))).trans (hsize x hx).1
    have he := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 256)
    rw [mul_assoc]
    exact ⟨le_trans (by exact_mod_cast hr) he, le_trans (by exact_mod_cast hv) he⟩

theorem cost_log (u : Sharp F) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Word, 2 ≤ x.length →
      (cost (F x) : ℝ) ≤ K * bits (x.length + 2) := by
  obtain ⟨D,hD⟩ := u.length
  refine ⟨1 + |D|, by positivity, fun x hx => ?_⟩
  have hn : 1 ≤ bits (x.length+2) := bits_one (by omega)
  have hl := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (bits_one hx)
  have hb : bits x.length ≤ bits (x.length+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < x.length))
      (by exact_mod_cast (by omega : x.length ≤ x.length+2))
  apply (hD x hx).trans
  rw [add_mul, one_mul]
  exact add_le_add ((sub_le_self _ hl).trans hb)
    ((le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg D) hn))

end Sharp
end PZK
