import LinearTest.RepairPotential

/-!
# Endpoint panel codes and terminal optimality

Local codes are represented by submodules of functions on the whole
triangle set. Only their restrictions to the incident triangles matter.
The panel submodules may include all extensions off the panel.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset
open scoped Classical BigOperators

variable {F V E T K : Type} [Field K] (G : Flags F V E T)
variable {L : V → Submodule K (T → K)} {P : E → Submodule K (T → K)}
variable {ξ : ℝ}

def Valid (L : V → Submodule K (T → K)) (z : V → T → K) : Prop := ∀ v, z v ∈ L v

def Compatible (L : V → Submodule K (T → K)) (P : E → Submodule K (T → K)) : Prop :=
  ∀ i, L (G.base i) ≤ P (G.edge i) ∧ L (G.head i) ≤ P (G.edge i)

variable [Fintype F]

def cell (e : E) := univ.filter fun i => G.edge i = e

def PanelDistance (P : E → Submodule K (T → K)) : Prop :=
  ∀ e a, a ∈ P e → (∃ j, G.edge j = e ∧ a (G.tri j) ≠ 0) →
    ((G.cell e).card : ℝ) ≤ 2 * ∑ j ∈ G.cell e, ind (a (G.tri j) ≠ 0)

def panelLoss (W : F → K) (a : T → K) (i : F) : ℝ :=
  ind (∃ j, G.edge j = G.edge i ∧ a (G.tri j) ≠ W j)

def supplied (P : E → Submodule K (T → K)) (v : V) (W : F → K) : Prop :=
  ∀ i ∈ G.star v, ∃ a ∈ P (G.edge i), ∀ j, G.edge j = G.edge i → a (G.tri j) = W j

def LocalAgreement (L : V → Submodule K (T → K)) (P : E → Submodule K (T → K)) (ξ : ℝ) : Prop :=
  ∀ v W, G.supplied P v W → G.avg v (fun i => ind (W i ≠ W (G.flip i))) < ξ →
    ∃ a ∈ L v, G.avg v (G.panelLoss W a) < 1/16

def Optimal (L : V → Submodule K (T → K)) (z : V → T → K) : Prop :=
  ∀ v a, a ∈ L v → G.incident (G.bad z) v ≤ G.avg v (G.hit z a)

theorem cell_distance (hp : G.PanelDistance P) (hc : G.Compatible L P)
    {z : V → T → K} (hz : Valid L z) (e : E) :
    (∑ i ∈ G.cell e, G.bad z i) ≤ 2 * ∑ i ∈ G.cell e, G.disagree z i := by
  by_cases h : ∃ j, G.edge j = e ∧ z (G.base j) (G.tri j) ≠ z (G.head j) (G.tri j)
  · obtain ⟨j,rfl,hd⟩ := h
    have hm := (P (G.edge j)).sub_mem ((hc j).1 (hz _)) ((hc j).2 (hz _))
    have ht := hp _ _ hm ⟨j,rfl,sub_ne_zero.mpr hd⟩
    have hb : (∑ i ∈ G.cell (G.edge j), G.bad z i) ≤ ((G.cell (G.edge j)).card : ℝ) := by
      simpa using sum_le_sum (s := G.cell (G.edge j)) fun i _ => (G.bad_mem z i).2
    refine (hb.trans ht).trans (le_of_eq ?_)
    congr 1
    apply sum_congr rfl
    intro i hi
    have he : G.edge i = G.edge j := (mem_filter.mp hi).2
    simp only [disagree,G.edge_base he,G.head_edge he,Pi.sub_apply,sub_ne_zero]
  · have hz' : (∑ i ∈ G.cell e, G.bad z i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have he : G.edge i = e := (mem_filter.mp hi).2
      rw [G.bad_iff,he,ind,if_neg h]
    rw [hz']
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => (ind_mem _).1)

theorem joint_distance [Fintype E] (hp : G.PanelDistance P) (hc : G.Compatible L P)
    {z : V → T → K} (hz : Valid L z) :
    (𝔼 i, G.bad z i)/4 ≤ 𝔼 i, G.bad z i * G.bad z (G.flip i) := by
  have h := sum_le_sum (s := univ) fun e _ => G.cell_distance hp hc hz e
  unfold cell at h
  rw [sum_fiberwise univ G.edge (G.bad z),← mul_sum,sum_fiberwise univ G.edge (G.disagree z)] at h
  have hh : (𝔼 i, G.bad z i) ≤ 2 * 𝔼 i, G.disagree z i := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (by positivity)
  linarith only [G.opposite_joint z,hh]

theorem neighbor_control (hc : G.Compatible L P) (ha : G.LocalAgreement L P ξ)
    {z : V → T → K} (hz : Valid L z) (ho : G.Optimal L z)
    (v : V) (hi : 1/16 ≤ G.incident (G.bad z) v) : ξ ≤ G.opposite (G.bad z) v := by
  by_contra! he
  let W := fun i => z (G.head i) (G.tri i)
  have hw : G.supplied P v W := by
    intro i _
    refine ⟨z (G.head i),(hc i).2 (hz _),?_⟩
    intro j hj
    simp only [W,G.head_edge hj]
  have hd : G.avg v (fun i => ind (W i ≠ W (G.flip i))) < ξ := by
    apply lt_of_le_of_lt _ he
    apply expect_le_expect
    intro i _
    apply le_trans _ (G.disagree_bad z (G.flip (G.swap i)))
    simp only [W,disagree,head,G.head_third,G.base_flip,G.tri_flip,G.tri_swap,le_refl]
  obtain ⟨a,hl,haa⟩ := ha v W hw hd
  exact (lt_irrefl _) ((hi.trans (ho v a hl)).trans_lt haa)

omit [Field K] in
theorem mismatch_move (z : V → T → K) (v : V) (a f : T → K) :
    (∑ i, G.mismatch (alter z v a) f i) ≤ (∑ i, G.mismatch z f i) + ((G.star v).card : ℝ) := by
  have eq : ((G.star v).card : ℝ) = ∑ i, if G.base i = v then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [eq,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · exact (ind_mem _).2.trans (le_add_of_nonneg_left (ind_mem _).1)
  · rename_i hn
    simp [mismatch,alter,hn]

theorem optimize {B : ℕ} (hb : ∀ v, (G.star v).card ≤ B) (f : T → K)
    (z : V → T → K) (hz : Valid L z) :
    ∃ y, Valid L y ∧ G.Optimal L y ∧ G.count y ≤ G.count z ∧
      (∑ i, G.mismatch y f i) ≤ (∑ i, G.mismatch z f i) + (B:ℝ) * G.count z := by
  by_cases ho : G.Optimal L z
  · exact ⟨z,hz,ho,le_rfl,le_add_of_nonneg_right (by positivity)⟩
  unfold Optimal at ho
  push_neg at ho
  obtain ⟨v,a,ha,hi⟩ := ho
  have hm := G.improve z v a hi
  have ha' : Valid L (alter z v a) := by
    intro u
    by_cases h : u = v
    · simp [alter,h,ha]
    · simp [alter,h,hz u]
  obtain ⟨y,hy,ho,hle,hcost⟩ := optimize hb f _ ha'
  refine ⟨y,hy,ho,hle.trans hm.le,hcost.trans ?_⟩
  have hm' : (G.count (alter z v a):ℝ) + 1 ≤ G.count z := by exact_mod_cast hm
  have hv : ((G.star v).card:ℝ) ≤ (B:ℝ) := by exact_mod_cast hb v
  linarith only [hv,G.mismatch_move z v a f,mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) B)]
termination_by G.count z

end LinearTest.Repair.Flags
