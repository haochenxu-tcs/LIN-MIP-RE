import Advance.PathTrace
import Advance.PathInverse

/-! # Canonical framing connection and exact transport on the lifted paths -/
noncomputable section
set_option maxHeartbeats 350000
namespace LinearTest.Path.Network
open Filter Equiv Expand Test Atom ChartsRecovery Framing
open Words (word)
open scoped Classical Topology

variable {Γ I D K : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ)

def connect (i : ℕ) (ι : K → D) {Q R : Type} [CommGroup R] (Y : K → Perm Q)
    (c : Q → (T.S i).Cell) (e : ∀ x, N.basis i (c x) R) (k : K) (x : Q) : MulAut R :=
  N.twist i [(ι k,true)] (c x) (c (Y k x)) (e x) (e (Y k x))

variable [l.IsCountablyGenerated]

theorem back_letter (ι : K → D) (z : K × Bool) :
    ∀ᶠ i in l, ∀ {Q R : Type} [CommGroup R] (Y : K → Perm Q)
        (c : Q → (T.S i).Cell) (e : ∀ x, N.basis i (c x) R) (x : Q),
      (T.S i).Pair (orient (U i) (ι z.1,z.2)) (δ i) (c ((orient Y z)⁻¹ x)) (c x) →
      backLetter Y (N.connect i ι Y c e) z x =
        N.twist i [(ι z.1,z.2)] (c ((orient Y z)⁻¹ x)) (c x) (e ((orient Y z)⁻¹ x)) (e x) := by
  rcases z with ⟨k,b⟩
  filter_upwards [N.twist_inverse [(ι k,true)]] with i hi
  intro Q R inst Y c e x hp
  cases b
  · simp only [orient,Bool.false_eq_true,ite_false,inv_inv] at hp
    have hq : (T.S i).Chain (U i) (δ i) [(ι k,true)] (c x) (c (Y k x)) :=
      Stage.chain_single.mpr (by simpa only [orient,ite_true,inv_inv] using hp.symm)
    simp only [orient,Bool.false_eq_true,ite_false,inv_inv,backLetter,connect]
    exact (hi _ _ hq (e x) (e (Y k x))).symm
  · exact congrArg (fun y => N.twist i [(ι k,true)] (c ((Y k)⁻¹ x)) (c y)
      (e ((Y k)⁻¹ x)) (e y)) (Perm.apply_inv_self (Y k) x)

theorem back_path (ι : K → D) (w : W K) :
    ∀ᶠ i in l, ∀ {Q R : Type} [CommGroup R] (Y : K → Perm Q)
        (c : Q → (T.S i).Cell) (e : ∀ x, N.basis i (c x) R) (x : Q),
      Trace (T.S i) (U i) (δ i) ι Y c w x →
      back Y (N.connect i ι Y c e) w x =
        N.twist i (rename ι w) (c (read Y w x)) (c x) (e (read Y w x)) (e x) := by
  induction w with
  | nil =>
    have hu : Tower.Returns l U [] := fixed_close _
    filter_upwards [N.twist_returns hu] with i hi
    intro Q R inst Y c e x _
    exact ((hi (c x) (c x) rfl).2 (e x)).symm
  | cons z w ih =>
    filter_upwards [ih,N.back_letter ι z,N.twist_composition (rename ι w) [(ι z.1,z.2)]]
      with i hi hj hk
    intro Q R inst Y c e x hx
    rw [Trace] at hx
    have h₁ := hi Y c e _ hx.2
    have h₂ := hj Y c e x hx.1
    have h₃ := hk _ _ _ ⟨hx.2.chain,Stage.chain_single.mpr hx.1⟩
      (e (read Y w ((orient Y z)⁻¹ x))) (e ((orient Y z)⁻¹ x)) (e x)
    rw [back,h₁,h₂]
    have hr : read Y (z::w) x = read Y w ((orient Y z)⁻¹ x) := by
      rw [ChartsRecovery.read,word,mul_inv_rev,Perm.mul_apply];rfl
    rw [hr]
    exact h₃.symm

end LinearTest.Path.Network
