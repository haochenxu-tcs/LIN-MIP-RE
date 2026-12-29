import Advance.LocalPadding
import Advance.QuotRestrict
/-! Extend the simultaneous equivariant edits from generators to every
element on the Kazhdan cover. No relation in the cover is required to hold
on the nose on a finite component. -/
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


theorem inverse_cost (h : Close e a u) :
    Close e (fun n => (a n)⁻¹) (fun n => (u n)⁻¹) := by
  unfold Close at *
  apply h.congr'
  filter_upwards with n
  unfold cost
  rw [← Decomp.pull_perm (u n) {x | (a n)⁻¹ (e n x) ≠ e n ((u n)⁻¹ x)}]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_setOf_eq,Perm.inv_apply_self,Ne]
  exact not_congr (by
    constructor
    · intro he
      apply (a n).injective
      rw [Perm.apply_inv_self,he]
    · intro he
      exact (congrArg (a n) he).symm.trans (Perm.apply_inv_self _ _))

theorem close_mul (h : Close e a u) (h' : Close e b v) :
    Close e (fun n => a n * b n) (fun n => u n * v n) := h.mul h'

theorem close_edit (h : Close e a u) (hn : near u v) : Close e a v :=
  h.edit (fun n x => v n x) hn

theorem close_reflect (he : FullRange e) (hu : Close e a u) (hv : Close e b v)
    (hn : near a b) : near u v := by
  have hh := (he.adjust hv hn)
  unfold Close at hu hh
  have hr := hu.add hh
  rw [add_zero] at hr
  refine squeeze_zero (fun _ => density_nonneg _) (fun n => ?_) hr
  apply density_union_bound
  intro x hx
  by_cases ho : a n (e n x) = e n (u n x)
  · exact Or.inr (fun q => hx ((e n).injective (ho.symm.trans q)))
  · exact Or.inl ho

variable {G I : Type} [Group G] {L : ℕ → Type} [∀ n, CommGroup (L n)]
  (A : ∀ n, Free (L n) (Y n)) (π : ∀ n, G → Perm (X n))
  (m : I → G) (τ : ∀ n, I → Perm (Y n))

def Lifted (e : ∀ n, X n ↪ Z n) (z : ∀ n, Y n ↪ Z n) (g : G) : Prop :=
  ∃ (w : ∀ n, Perm (Z n)) (t : ∀ n, Perm (Y n)),
    Close e w (fun n => π n g) ∧ Close z w t ∧
    ∀ n a y, t n ((A n).act a y) = (A n).act a (t n y)

theorem lift_all (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hm : ∀ g k, Hon.Panel.Close atTop (fun n => π n g * π n k) (fun n => π n (g*k)))
    (hc : ∀ n i a y, τ n i ((A n).act a y) = (A n).act a (τ n i y))
    (ht : ∀ i, ∃ w, Close e w (fun n => π n (m i)) ∧ Close z w (fun n => τ n i))
    (g : G) : Lifted A π e z g := by
  have hg : g ∈ Subgroup.closure (Set.range m) := by rw [hgen]; exact Subgroup.mem_top _
  have h1 : Hon.Panel.Close atTop (fun _ => 1) (fun n => π n 1) := by
    have hh := hm 1 1
    rw [one_mul] at hh
    have h := hh.symm.mul (Hon.Panel.Close.refl (fun n => (π n 1)⁻¹))
    simpa only [mul_inv_cancel,mul_inv_cancel_right] using h
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    obtain ⟨w,hw,hz⟩ := ht i
    exact ⟨w,fun n => τ n i,hw,hz,fun n => hc n i⟩
  | one =>
    have ho (D : ℕ → Type) [∀ n, Fintype (D n)] (r : ∀ n, D n ↪ Z n) : Close r 1 1 := by
      simp [Close,cost_one]
    exact ⟨1,1,close_edit (ho X e) h1,ho Y z,fun _ _ _ => rfl⟩
  | mul g k _ _ h k' =>
    obtain ⟨a,b,ha,hb,hc⟩ := h
    obtain ⟨a',b',ha',hb',hc'⟩ := k'
    refine ⟨_,_,close_edit (close_mul ha ha') (hm g k),close_mul hb hb',?_⟩
    intro n r y
    simp only [Perm.mul_apply,hc',hc]
  | inv g _ h =>
    obtain ⟨a,b,ha,hb,hc⟩ := h
    have hh := hm g⁻¹ g
    rw [inv_mul_cancel] at hh
    have hnear := (hh.trans h1.symm).mul (Hon.Panel.Close.refl (fun n => (π n g)⁻¹))
    simp only [mul_inv_cancel_right,one_mul] at hnear
    refine ⟨_,_,close_edit (inverse_cost ha) hnear.symm,inverse_cost hb,?_⟩
    intro n r y
    apply (b n).injective
    rw [Perm.apply_inv_self,hc,Perm.apply_inv_self]

end LinearTest.PanelRepair
