import Advance.LocalDown
import Advance.LocalPadded
import Advance.LocalActive

/-! Both spaces are embedded in one enlargement. Expansion and the free
action are used only on the final component. Fixed words are lifted
independently, then multiplication and overlap are recovered in density. -/
noncomputable section
namespace LinearTest.PanelRepair
open Finset Equiv Filter ExpanderMass Pruning PanelEdits
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000

variable {X Y Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    {e : ∀ n, X n ↪ Z n} {z : ∀ n, Y n ↪ Z n}
    {u v : ∀ n, Perm (X n)} {a b : ∀ n, Perm (Z n)}

namespace Template
open Atlas Repair Repair.Flags BitGame
variable {G I : Type} [Group G] [Fintype I] {L : ℕ → Type} [∀ n, CommGroup (L n)]
    [∀ n, Fintype (L n)] {p m : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [Nonempty Q]
    (D : Template p Q) (A : ∀ n, Free (L n) (Y n))
    (π : ∀ n, G → Perm (X n)) (a : I → G) (τ : ∀ n, I → Perm (Y n))
    (k : ∀ i, D.J i → G)

def familyAt (i : Fin 3) (n : ℕ) (x : D.J i) := π n (k i x)

theorem transported {h δ η : ℝ} (hp : Sufficient m p δ η)
    (hd : ∀ i, p ≤ Fintype.card (D.U i) ∧ Fintype.card (D.U i) ≤ p^m)
    (hh : 0 < h) (hx : ∀ n, Expands (τ n) h)
    (he : FullRange e) (hz : FullRange z)
    (hgen : Subgroup.closure (Set.range a) = ⊤)
    (hm : ∀ g j, Hon.Panel.Close atTop (fun n => π n g * π n j) (fun n => π n (g*j)))
    (hc : ∀ n i b y, τ n i ((A n).act b y) = (A n).act b (τ n i y))
    (ht : ∀ i, ∃ w, Close e w (fun n => π n (a i)) ∧ Close z w (fun n => τ n i))
    (hv : ∀ i s t, Tendsto (fun n => density
      {x | π n (k i s) (π n (k i t) x) ≠ π n (k i (s*t)) x}) atTop (𝓝 0))
    (hg : D.Common (D.familyAt π k))
    (w : I → List D.Letter) (γ : I → Perm Q)
    (hw : ∀ i, near (evaluate (D.read (D.familyAt π k)) (w i))
      (fun n => prodCongr (π n (a i)) (γ i))) :
    let c := lower (1/Real.sqrt p) η / (2*(Fintype.card Q:ℝ))
    ∃ U : ∀ i n, D.J i → Perm (Y n), D.Corrects U A c ∧
      ∀ f : ∀ n, Z n → ZMod p, D.GoodInput (D.familyAt π k) (fun n => f n ∘ e n) →
        D.GoodInput U (fun n => f n ∘ z n) := by
  let V := D.familyAt π k
  have aux := fun i x => lift_all A π a τ hgen hm hc ht (k i x)
  unfold Lifted at aux
  choose u v hu hv' hc' using aux
  let W := fun i n (x : D.J i) => u i x n
  let U := fun i n (x : D.J i) => v i x n
  have ho : ∀ i t, Close e (fun n => W i n t) (fun n => V i n t) := hu
  have hr : ∀ i t, Close z (fun n => W i n t) (fun n => U i n t) := hv'
  have hvZ := D.move_product W V ho he hv
  have hvY := D.down_product U W hz hr hvZ
  have hgY := D.down_common U W hz hr (D.move_common W V ho he hg)
  letI : ∀ n, MulAction (L n) (Y n × Q) := fun n => liftAction (A n) Q
  have hb : ∀ n (b : L n) (x : Y n × Q), b • x = ((A n).act b x.1,x.2) := fun _ _ _ => rfl
  refine ⟨U,D.corrected_expander U A hb hp hd
    (fun i n b t y => hc' i t n b y) hvY hgY τ hh hx (fun _ i _ => γ i) w ?_,?_⟩
  · intro i
    obtain ⟨s,hs,hs'⟩ := ht i
    have c₁ := close_words (D.read W) (D.read V) (e := FullRange.prod e Q)
      (fun j => D.close_raw W V ho j.1.1 (D.translation j.1 j.2)) (w i)
    have c₂ := close_words (D.read W) (D.read U) (e := FullRange.prod z Q)
      (fun j => D.close_raw W U hr j.1.1 (D.translation j.1 j.2)) (w i)
    have h₁ := (he.paired Q).lift c₁ (FullRange.pair_close hs (γ i)) (hw i)
    have hn := close_reflect (hz.paired Q) c₂ (FullRange.pair_close hs' (γ i)) h₁
    unfold near at hn
    simp only [Equiv.prodCongr_apply] at hn
    exact hn
  · intro f hf
    exact D.down_color U W hz hr f (D.move_color W V ho he f hf)

end Template
end LinearTest.PanelRepair
