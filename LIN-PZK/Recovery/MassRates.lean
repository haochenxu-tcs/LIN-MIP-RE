import Recovery.MassDiagonal
import Recovery.MassEdits
import Recovery.MassSlots

/-!
# Vanishing error in the repaired pair actions and panel gluings

The defects at individual multiplication equations and panel moves are
combined by a finite union bound. Both the actions and the equivariant
bijections live on the unchanged diagonal product.
-/
noncomputable section
namespace LinearTest.PanelRepair
open Finset Filter ExpanderMass Pruning.PanelEdits Pruning.Corners.ChamberSlots Repair
open scoped Classical Topology

section Union
variable {X : Type} [Fintype X] {I : Type} [Fintype I]

theorem union_bound (B : Set X) (S : I → Set X)
    (hc : ∀ x ∈ B, ∃ i, x ∈ S i) : density B ≤ ∑ i, density (S i) := by
  rw [← avg_ind]
  simp_rw [← avg_ind (S _)]
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  by_cases hx : x ∈ B
  · obtain ⟨i,hi⟩ := hc x hx
    refine le_trans ?_ (single_le_sum (f := fun i => ind (x ∈ S i))
      (fun _ _ => (ind_mem _).1) (mem_univ i))
    simp [ind,hx,hi]
  · rw [ind,if_neg hx]
    exact sum_nonneg fun _ _ => (ind_mem _).1

theorem vanishing_union {Y : ℕ → Type} [∀ n, Fintype (Y n)]
    (B : ∀ n, Set (Y n)) (S : ∀ n, I → Set (Y n))
    (hc : ∀ n, ∀ x ∈ B n, ∃ i, x ∈ S n i)
    (ht : ∀ i, Tendsto (fun n => density (S n i)) atTop (𝓝 0)) :
    Tendsto (fun n => density (B n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => density_nonneg _) (fun n => union_bound _ _ (hc n)) ?_
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun i _ => ht i)

end Union

section Sequence
variable {A X : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)] [∀ n, Fintype (X n)]
    {H Q : Type} [Group H] [Fintype H] [Fintype Q] [Nonempty Q]

theorem diagonal_sequence (P : ∀ n, Free (A n) (X n)) (D : Free H Q)
    (U : ∀ n, H → Equiv.Perm (X n))
    (hc : ∀ n a h x, U n h ((P n).act a x) = (P n).act a (U n h x))
    (ht : ∀ h k, Tendsto (fun n => density {x | U n h (U n k x) ≠ U n (h*k) x}) atTop (𝓝 0)) :
    ∃ R : ∀ n, Free (A n × H) (X n × Q),
      (∀ n a x, (R n).act (a,1) x = ((P n).act a x.1,x.2)) ∧
      ∀ h, Close (fun n => Function.Embedding.refl (X n × Q))
        (fun n => (R n).perm (1,h)) (fun n => Table.diagonal D (U n) h) := by
  choose R hR he using fun n => Table.diagonal_repair (P n) D (U n) (hc n)
  let B := fun n => {x | ¬Table.valid (fun h => U n h) x}
  have hb : Tendsto (fun n => density (B n)) atTop (𝓝 0) := by
    refine vanishing_union (I:=H × H) B (fun n t => {x | U n t.1 (U n t.2 x) ≠ U n (t.1*t.2) x}) ?_
      (fun t : H × H => ht t.1 t.2)
    intro n x hx
    by_contra hh
    apply hx
    intro h k
    by_contra he
    exact hh ⟨(h,k),he⟩
  refine ⟨R,hR,fun h => ?_⟩
  unfold Close
  refine squeeze_zero (fun _ => cost_nn _ _ _) ?_ hb
  intro n
  unfold cost
  rw [← avg_ind,← avg_ind,← univ_product_univ,expect_product]
  apply expect_le_expect
  intro x _
  apply expect_le univ_nonempty
  intro z _
  apply ind_mono
  intro hbad
  exact fun hx => hbad (he n x hx z h)

theorem glue_sequence (P R : ∀ n, Free (A n × H) (X n))
    (ha : ∀ n a x, (P n).act (a,1) x = (R n).act (a,1) x)
    (U : ∀ n, H → Equiv.Perm (X n))
    (hp : ∀ h, Close (fun n => Function.Embedding.refl (X n))
      (fun n => (P n).perm (1,h)) (fun n => U n h))
    (hr : ∀ h, Close (fun n => Function.Embedding.refl (X n))
      (fun n => (R n).perm (1,h)) (fun n => U n h)) :
    ∃ e : ∀ n, Equiv.Perm (X n),
      (∀ n a x, e n ((P n).act (a,1) x) = (P n).act (a,1) (e n x)) ∧
      (∀ n h x, e n ((P n).act (1,h) x) = (R n).act (1,h) (e n x)) ∧
      Close (fun n => Function.Embedding.refl (X n)) e 1 := by
  choose e he hq hw using fun n => (P n).glue (R n) (ha n)
  refine ⟨e,he,hq,?_⟩
  change Tendsto (fun n => density {x | e n x ≠ x}) atTop (𝓝 0)
  apply vanishing_union (I:=H) _ (fun n h => {x | (P n).act (1,h) x ≠ (R n).act (1,h) x})
  · intro n x hx
    by_contra h
    apply hx
    apply hw
    intro u
    by_contra he
    exact h ⟨u,he⟩
  intro h
  let f := fun n => density {x | (P n).act (1,h) x ≠ U n h x}
  let g := fun n => density {x | (R n).act (1,h) x ≠ U n h x}
  have hf : Tendsto f atTop (𝓝 0) := hp h
  have hg : Tendsto g atTop (𝓝 0) := hr h
  have hfg := hf.add hg
  rw [add_zero] at hfg
  refine squeeze_zero (fun _ => density_nonneg _) ?_ hfg
  intro n
  apply density_union_bound
  intro x hx
  by_cases h₀ : (P n).act (1,h) x = U n h x
  · exact Or.inr (fun hh => hx (h₀.trans hh.symm))
  · exact Or.inl h₀

end Sequence
end LinearTest.PanelRepair
