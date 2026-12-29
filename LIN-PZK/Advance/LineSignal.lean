import Advance.LineSignalMass

/-! # Uniform separation between decoded zero and nonzero colors -/
noncomputable section
namespace LinearTest.Expand.Ready
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame Character
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
open LinearTest.Repair (ind ind_mem)

variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (D : Ready M h k) {p : ℕ} [Fact p.Prime]
    (S : ∀ n, Slice ↥(D.Y n) (M (n+k)).A p)
    {c : ℝ} (hv : ∀ n, (S n).Valid (D.act n) c)
    (ht : Tendsto (fun n => (S n).retained) atTop (𝓝 1))

include hv ht in
theorem signal_gap (F : ∀ n, D.Z n → ZMod p) (g : ∀ n, Fin (S n).size → ZMod p)
    (hg : ∀ n, g n ∈ (S n).code)
    (hr : Tendsto (fun n => repair ((S n).decode (D.z n) (g n)) (F n)) atTop (𝓝 0))
    (hc : 0 < c) {t : ℝ} (hp : 0 < t) :
    ∀ᶠ n in atTop, (density {x | F n (D.e n x) ≠ 0} < t ∧ g n = 0) ∨
      (c/2 ≤ density {x | F n (D.e n x) ≠ 0} ∧ 0 < (S n).size ∧ g n ≠ 0) := by
  haveI : ∀ n, Nonempty (D.Z n) := fun n => ⟨(D.ne n).choose⟩
  haveI : ∀ n, Nonempty ↥(D.Y n) := fun n => (D.ne n).to_subtype
  have h₁ := D.fullRange
  have h₂ := D.subRange
  unfold FullRange at h₁ h₂
  have he := ((h₁.add h₂).add (ht.const_sub 1)).add hr
  rw [zero_add,sub_self,zero_add,zero_add] at he
  filter_upwards [ht.eventually_const_lt zero_lt_one,he.eventually_lt_const
    (lt_min hp (half_pos hc))] with n hs he'
  have hm := abs_le.mp (signal_change (S n) (hv n) hs (D.e n) (D.z n) (F n))
  by_cases hn : g n = 0
  · refine Or.inl ⟨?_,hn⟩
    have hh : repair ((S n).decode (D.z n) (g n)) (F n) =
        (𝔼 i, ind (F n (D.z n ((S n).link i)) ≠ 0)) := by
      rw [hn]
      exact LinearTest.Repair.Cover.ham_avg (F n ∘ (D.z n) ∘ (S n).link) 0
    have h := (lt_min_iff.mp he').1
    rw [hh] at h
    linarith only [hm.2,h]
  · refine Or.inr ⟨?_,(hv n).size hs,hn⟩
    have hh := signal_code (S n) (hv n) hs (D.z n) (F n) (g n) (hg n) hn
    linarith only [hm.1,(lt_min_iff.mp he').2,hh]

end LinearTest.Expand.Ready
