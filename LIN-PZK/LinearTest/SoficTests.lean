import LinearTest.SoficQuotient
import LinearTest.TestLimit

/-! # The original tape and pullback colors under a diagonal Cartesian power -/
noncomputable section
namespace LinearTest.Sofic
open Finset Equiv Hamming Words Atom Parity
open scoped Classical Topology BigOperators

variable {X I : Type} [Fintype X] [Nonempty X] {k : ℕ} {p : ℕ} [Fact p.Prime]

def scoreLoss (u : Test.W I → Bool) (S : I → Perm X) (f : X → ZMod p) : Test I → ℝ
  | .raw w => if u w then d (word (orient S) w) 1 else 0
  | .mask l => Atom.failure (Character.observed f (Test.queries S l))
  | .second a b => Atom.failure (Affine.delta (MonoidHom.id _) (word (orient S) a)
      (Affine.delta (MonoidHom.id _) (word (orient S) b) f))

omit [Nonempty X] in
theorem score_nonneg (u : Test.W I → Bool) (S : I → Perm X) (f : X → ZMod p) (v : Test I) :
    0 ≤ scoreLoss u S f v := by
  cases v with
  | raw w => rw [scoreLoss]; split; exact invariant.nonneg _ _; exact le_rfl
  | mask _ | second _ _ => rw [scoreLoss,Atom.failure]; positivity

theorem score_raise (j : Fin k) (u : Test.W I → Bool) (S : I → Perm X) (f : X → ZMod p)
    (v : Test I) :
    scoreLoss u (raise k S) (fun x => f (x j)) v ≤ k * scoreLoss u S f v := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt (Fin.pos j))
  cases v with
  | raw w =>
    rw [scoreLoss,scoreLoss]
    split
    · unfold raise
      rw [← Test.word_map]
      simpa only [map_one] using d_pow_le (word (orient S) w) 1 k
    · simp
  | mask l =>
    apply le_trans _ (le_mul_of_one_le_left (score_nonneg _ _ _ _) hk)
    rw [scoreLoss,scoreLoss,funext (mask_apply S l j f),field_mean]
  | second a b =>
    apply le_trans _ (le_mul_of_one_le_left (score_nonneg _ _ _ _) hk)
    rw [scoreLoss,scoreLoss,funext (second_apply S a b j f),field_mean]

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}

theorem original_loss (u : Test.W I → Bool) (S : I → Perm (Pt r)) (f : A → ZMod p)
    (v : Test I) : scoreLoss u S (liftColor r f) v = Test.pointLoss u S f v := by
  cases v with
  | raw w =>
    rw [scoreLoss,Test.pointLoss]
    split
    · unfold d ExpanderMass.density ExpanderMass.points ham moved N
      congr 3
      ext x
      simp only [mem_filter,Set.mem_setOf_eq,Equiv.Perm.one_apply]
    · rfl
  | mask _ | second _ _ => rfl

theorem raised_mean [Nonempty (Pt r)] (j : Fin k) (u : Test.W I → Bool)
    (S : I → Perm (Pt r)) (f : A → ZMod p) {t : ℕ} (v : Bits t → Test I) :
    (𝔼 z, scoreLoss u (raise k S) (fun x => liftColor r f (x j)) (v z)) ≤
      k * (𝔼 z, Test.pointLoss u S f (v z)) := by
  rw [mul_expect]
  apply expect_le_expect
  intro z _
  rw [← original_loss]
  exact score_raise j u S _ _

end LinearTest.Sofic
