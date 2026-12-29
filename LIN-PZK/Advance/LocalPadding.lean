import Recovery.MassTransfer

/-! Costs of editing the component on a slightly larger point space.
All original errors are measured on the original space. -/
noncomputable section
namespace LinearTest.PanelRepair
open Finset Equiv Repair Filter ExpanderMass
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000
attribute [local instance] Atlas.sourceF
open Pruning Pruning.PanelEdits
variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {Q : Type} [Fintype Q] [Nonempty Q]
    {e : ∀ n, X n ↪ Y n}

def FullRange (e : ∀ n, X n ↪ Y n) := Tendsto (fun n => density (Set.range (e n))ᶜ) atTop (𝓝 0)


namespace FullRange
theorem small {s : ∀ n, Set (Y n)} (h : FullRange e)
    (hs : Tendsto (fun n => density (e n ⁻¹' s n)) atTop (𝓝 0)) :
    Tendsto (fun n => density (s n)) atTop (𝓝 0) := by
  unfold FullRange at h
  have hh := hs.add h
  rw [add_zero] at hh
  exact squeeze_zero (fun _ => density_nonneg _)
    (fun n => sub_le_iff_le_add.mp (pull_lower (e n) (s n))) hh

theorem restrict {s : ∀ n, Set (Y n)} (h : FullRange e)
    (hs : Tendsto (fun n => density (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => density (e n ⁻¹' s n)) atTop (𝓝 0) := by
  unfold FullRange at h
  have hh := hs.add h
  rw [add_zero] at hh
  exact squeeze_zero (fun _ => density_nonneg _) (fun n => pull_upper _ _) hh

def prod (e : ∀ n, X n ↪ Y n) (Q : Type) (n : ℕ) : X n × Q ↪ Y n × Q :=
  (e n).prodMap (Function.Embedding.refl Q)

theorem fst {Z : Type} [Fintype Z] (A : Set Z) :
    density {x : Z × Q | x.1 ∈ A} = density A := by
  rw [← Corners.ChamberSlots.avg_ind,← Corners.ChamberSlots.avg_ind,
      ← univ_product_univ,expect_product]
  refine expect_congr rfl fun x _ => ?_
  change (𝔼 _j : Q, ind (x ∈ A)) = _
  rw [expect_const univ_nonempty]

theorem paired (h : FullRange e) (Q : Type) [Fintype Q] [Nonempty Q] : FullRange (prod e Q) := by
  unfold FullRange at h
  apply h.congr'
  filter_upwards with n
  rw [← fst (Q := Q)]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_range]
  constructor
  · rintro hn ⟨a,ha⟩
    exact hn ⟨a.1,congrArg Prod.fst ha⟩
  · rintro hn ⟨a,ha⟩
    exact hn ⟨(a,x.2),Prod.ext ha rfl⟩

variable {u v : ∀ n, Perm (X n)} {a b : ∀ n, Perm (Y n)}

theorem adjust (h : FullRange e) (hc : Close e b v) (hn : near a b) : Close e a v := by
  have hp := h.restrict (s := fun n => {x | a n x ≠ b n x}) hn
  unfold Close at *
  have hh := hp.add hc
  rw [add_zero] at hh
  refine squeeze_zero (fun n => cost_nn ..) (fun n => ?_) hh
  apply density_union_bound
  intro x hx
  by_cases he : a n (e n x) = b n (e n x)
  · exact Or.inr (fun q => hx (he.trans q))
  · exact Or.inl he

theorem lift (h : FullRange e) (ha : Close e a u) (hb : Close e b v) (hu : near u v) :
    near a b := by
  refine h.small (s := fun n => {x | a n x ≠ b n x}) ?_
  have he := ha.edit (fun n x => v n x) hu
  unfold Close at hb
  have hh := he.add hb
  rw [add_zero] at hh
  refine squeeze_zero (fun n => density_nonneg _) (fun n => ?_) hh
  apply density_union_bound
  intro x hx
  by_cases h' : a n (e n x) = e n (v n x)
  · exact Or.inr (fun q => hx (h'.trans q.symm))
  · exact Or.inl h'

theorem pair_close (hu : Close e a u) (w : Perm Q) :
    Close (prod e Q) (fun n => Equiv.prodCongr (a n) w) (fun n => Equiv.prodCongr (u n) w) := by
  unfold Close at hu
  apply hu.congr'
  filter_upwards with n
  unfold cost
  rw [← fst (Q := Q)]
  congr 1
  ext x
  change (a n (e n x.1) ≠ e n (u n x.1)) ↔
    ((a n (e n x.1),w x.2) ≠ (e n (u n x.1),w x.2))
  simp

end FullRange
end LinearTest.PanelRepair
