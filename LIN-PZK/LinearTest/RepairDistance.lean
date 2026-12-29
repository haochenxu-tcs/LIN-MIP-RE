import LinearTest.RepairCode

/-! # Distance and local testability on a retained connected component. -/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset
open scoped Classical BigOperators

variable {F V E T K : Type} [Field K] [Fintype F] (G : Flags F V E T)
variable {L : V → Submodule K (T → K)} {P : E → Submodule K (T → K)} {β ξ : ℝ}

def VertexDistance (L : V → Submodule K (T → K)) : Prop :=
  ∀ v a, a ∈ L v → (∃ i ∈ G.star v, a (G.tri i) ≠ 0) →
    1/2 ≤ G.avg v (fun i => ind (a (G.tri i) ≠ 0))

def active (f : T → K) (v : V) := ind (∃ i ∈ G.star v, f (G.tri i) ≠ 0)

theorem active_lower (hv : G.VertexDistance L)
    {f : T → K} (hf : f ∈ G.code L) (v : V) :
    G.active f v * (1/2) ≤ G.avg v (fun i => ind (f (G.tri i) ≠ 0)) := by
  obtain ⟨z,hz,he⟩ := hf
  have eq (i : F) (hi : i ∈ G.star v) : z v (G.tri i) = f (G.tri i) := by
    simpa only [G.mem_star.mp hi] using he i
  unfold active ind
  split
  · rename_i h
    obtain ⟨i,hi,hn⟩ := h
    rw [one_mul]
    apply le_trans (hv v (z v) (hz v) ⟨i,hi,by rw [eq _ hi];exact hn⟩)
    apply expect_le_expect
    intro j hj
    rw [eq _ hj]
    exact le_rfl
  · rw [zero_mul]
    exact expect_nonneg fun _ _ => (ind_mem _).1

theorem active_upper (f : T → K) (i : F) : ind (f (G.tri i) ≠ 0) ≤
    G.active f (G.base i) * G.active f (G.head i) := by
  by_cases hn : f (G.tri i) ≠ 0
  · have h₁ : G.active f (G.base i) = 1 :=
      if_pos ⟨i,G.mem_star.mpr rfl,hn⟩
    have h₂ : G.active f (G.head i) = 1 :=
      if_pos ⟨G.swap i,G.mem_star.mpr rfl,by rwa [G.tri_swap]⟩
    rw [h₁,h₂,one_mul]
    exact (ind_mem _).2
  rw [ind,if_neg hn]
  exact mul_nonneg (ind_mem _).1 (ind_mem _).1

theorem active_pos (hf : G.Full) {f : T → K} (hn : f ≠ 0) :
    0 < 𝔼 i, G.active f (G.base i) := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hn
  obtain ⟨i,rfl⟩ := hf.1 t
  have h : G.active f (G.base i) = 1 := if_pos ⟨i,G.mem_star.mpr rfl,ht⟩
  haveI : Nonempty F := ⟨i⟩
  rw [Fintype.expect_eq_sum_div_card]
  exact div_pos (sum_pos' (fun _ _ => (ind_mem _).1) ⟨i,mem_univ _,h.symm ▸ zero_lt_one⟩) (by positivity)

variable [Fintype V] [Nonempty F]

theorem distance (hf : G.Full) (hu : G.Upper β) (hc : G.Connected)
    (hb : 0 ≤ β) (hb' : β < 1/2) (hv : G.VertexDistance L)
    {f : T → K} (hm : f ∈ G.code L) (hn : f ≠ 0) :
    (1/2) * (1/2 - β/(1-β)) ≤ 𝔼 i, ind (f (G.tri i) ≠ 0) := by
  have hlo := sum_le_sum (s:=univ) fun v _ =>
    mul_le_mul_of_nonneg_left (G.active_lower hv hm v) (G.μ_nn v)
  rw [G.tower] at hlo
  simp only [← mul_assoc,← sum_mul,G.tower_base] at hlo
  have hs := G.walk hu hb hb' hc (G.active f)
  have he (v : V) : (G.active f v)^2 = G.active f v := by
    unfold active ind;split <;> norm_num
  simp only [he] at hs
  have hup := (expect_le_expect (s:=univ) (fun i _ => G.active_upper f i)).trans hs
  have h := hlo.trans hup
  have hh : 1/2 - β/(1-β) ≤ (𝔼 i, G.active f (G.base i)) := by
    apply le_of_mul_le_mul_left _ (G.active_pos hf hn)
    linarith only [h]
  linarith only [hh,hlo]

def accepts (L : V → Submodule K (T → K)) (f : T → K) (v : V) : Prop :=
  ∃ a ∈ L v, ∀ i ∈ G.star v, a (G.tri i) = f (G.tri i)

def reject (L : V → Submodule K (T → K)) (f : T → K) :=
  𝔼 i, ind (¬ G.accepts L f (G.base i))

omit [Fintype V] [Nonempty F] in
theorem initial_views (L : V → Submodule K (T → K)) (f : T → K) :
    ∃ z, Valid L z ∧ (𝔼 i, G.mismatch z f i) ≤ G.reject L f ∧
      (𝔼 i, G.bad z i) ≤ 2 * G.reject L f := by
  have hs (v : V) : ∃ a ∈ L v, G.accepts L f v →
      ∀ i ∈ G.star v, a (G.tri i) = f (G.tri i) := by
    by_cases h : G.accepts L f v
    · obtain ⟨a,ha,he⟩ := h
      exact ⟨a,ha,fun _ => he⟩
    · exact ⟨0,(L v).zero_mem,fun hh => (h hh).elim⟩
  choose z hz he using hs
  let r := fun i => ind (¬ G.accepts L f (G.base i))
  have h₁ (i : F) : G.mismatch z f i ≤ r i :=
    ind_mono fun hi hh => hi (he _ hh i (G.mem_star.mpr rfl))
  have h₂ (i : F) : G.bad z i ≤ r i + r (G.swap i) := by
    apply le_trans _ (ind_or _ _)
    rw [G.bad_iff]
    apply ind_mono
    rintro ⟨j,hj,hn⟩
    by_contra! hh
    rw [G.edge_base hj,G.head_edge hj] at hn
    have hs' := he _ hh.2 (G.swap j) (G.mem_star.mpr (G.head_edge hj))
    rw [G.tri_swap] at hs'
    exact hn ((he _ hh.1 j (G.mem_star.mpr (G.edge_base hj))).trans hs'.symm)
  refine ⟨z,hz,expect_le_expect fun i _ => h₁ i,?_⟩
  have h := expect_le_expect (s:=univ) (fun i _ => h₂ i)
  rw [expect_add_distrib,G.swap_expect,← two_mul] at h
  exact h

theorem testability [Fintype E] (hf : G.Full) (hu : G.Upper β) (hc : G.Connected)
    (hb : 0 ≤ β) (hb' : β < 1/16)
    (hξ : 0 < ξ) (hξ' : 2*(β/(1-β)) + β < ξ/256)
    (hd : G.PanelDistance P) (hp : G.Compatible L P) (ha : G.LocalAgreement L P ξ)
    {B : ℕ} (hbnd : ∀ v, (G.star v).card ≤ B) (f : T → K)
    (hs : G.reject L f < ξ/1024) :
    ∃ g ∈ G.code L, (𝔼 i, ind (g (G.tri i) ≠ f (G.tri i))) ≤
      (1 + 2*(B:ℝ)) * G.reject L f := by
  obtain ⟨z,hz,h₁,h₂⟩ := G.initial_views L f
  obtain ⟨g,hg,hg'⟩ := G.repair hf hu hc hb hb' hξ hξ' hd hp ha hbnd z hz
    (by linarith only [h₂,hs]) f
  exact ⟨g,hg,by linarith only [hg',h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) B)]⟩

end LinearTest.Repair.Flags
