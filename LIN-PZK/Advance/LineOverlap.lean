import Advance.BackShift
import Recovery.FrMotion

/-! # Uniform vanishing overlap of distinct shifts on the original links -/
noncomputable section
namespace LinearTest.Expand
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
open LinearTest.Repair (ind ind_mem)

open Character

theorem link_overlap_bound {B Y Z X Ω : Type} [CommGroup B] [Fintype B] [Fintype Y]
    {p : ℕ} [Fact p.Prime] {A : Free B Y} {c : ℝ} (S : Slice Y B p)
    (hs : S.Valid A c) (z : Y ↪ Z) (e : X ↪ Z) (w : Y → X)
    (v : X ↪ Ω) (g : Fin S.size → ZMod p) :
    Framing.overlap (S.decode (v ∘ w) g) ≤ 2 * ham (e ∘ w ∘ S.link) (z ∘ S.link) := by
  let f := z ∘ S.link
  let q := e ∘ w ∘ S.link
  let r := v ∘ w ∘ S.link
  unfold Framing.overlap
  refine Finset.sup_le fun a _ => Finset.sup_le fun b _ => ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact Nat.zero_le _
  rw [if_neg hab]
  let u := S.τ a⁻¹
  let t := S.τ b⁻¹
  have hi (i) : (f ∘ u) i ≠ (f ∘ t) i := by
    intro he
    have hh : S.link (S.τ a⁻¹ i) = S.link (S.τ b⁻¹ i) := z.injective he
    rw [hs.equiv,hs.equiv] at hh
    exact hab (inv_injective (A.inj _ hh))
  have hfull : ham (f ∘ u) (f ∘ t) = S.size := by
    unfold ham
    rw [Finset.filter_eq_self.mpr (fun i _ => hi i), card_univ, Fintype.card_fin]
  have hmid : ham (q ∘ u) (q ∘ t) ≤ ham (r ∘ u) (r ∘ t) := by
    apply card_le_card
    intro i h
    exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp h).2 (congrArg e (v.injective he))⟩
  have h1 := ham_triangle (f ∘ u) (q ∘ u) (f ∘ t)
  have h2 := ham_triangle (q ∘ u) (q ∘ t) (f ∘ t)
  have h3 := ham_perm q f u
  have h4 := ham_perm q f t
  rw [ham_symm (q ∘ u) (f ∘ u)] at h3
  change S.size - ham (r ∘ u) (r ∘ t) ≤ 2*ham q f
  omega

namespace Ready
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (D : Ready M h k) {p : ℕ} [Fact p.Prime]
    (S : ∀ n, Slice ↥(D.Y n) (M (n+k)).A p)
    {c : ℝ} (hv : ∀ n, (S n).Valid (D.act n) c)
    (ht : Tendsto (fun n => (S n).retained) atTop (𝓝 1))

variable {Ω : ℕ → Type} (v : ∀ n, X (n+k) ↪ Ω n)
    (g : ∀ n, Fin (S n).size → ZMod p)

include hv ht in
theorem overlap_limit :
    Tendsto (fun n => (Framing.overlap (D.chart S (fun n => ⇑(v n)) g n) : ℝ) /
      (D.chart S (fun n => ⇑(v n)) g n).size) atTop (𝓝 0) := by
  let E := fun n => {z : D.Z n | D.e n (back (D.e n) z) ≠ z}
  have hE : Tendsto (fun n => density ((D.e n) ⁻¹' E n)) atTop (𝓝 0) := by
    have h0 (n) : (D.e n) ⁻¹' E n = ∅ := by ext; simp [E,back_inv]
    simp only [h0]
    simp [density,points]
  have h := (D.small_event S hv ht E hE).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  have hb := link_overlap_bound (S n) (hv n) (D.z n) (D.e n) (D.toOld n) (v n) (g n)
  have hh := div_le_div_of_nonneg_right
    (show (Framing.overlap (D.chart S (fun n => ⇑(v n)) g n) : ℝ) ≤
      2 * (ham (D.e n ∘ D.toOld n ∘ (S n).link) (D.z n ∘ (S n).link) : ℝ) by
        exact_mod_cast hb) (Nat.cast_nonneg (α:=ℝ) (S n).size)
  rw [mul_div_assoc,LinearTest.Repair.Cover.ham_avg] at hh
  exact hh

end Ready
end LinearTest.Expand
