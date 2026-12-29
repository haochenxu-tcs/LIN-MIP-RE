import Recovery.MassAux
import Recovery.MassCopies
import Recovery.MassRates

/-!
# Near-identity gluings give a vanishing malformed mask

Label the three copies 12, 13, 23. The common panel types are, in that
order, the first slots of 12 and 13, the second slot of 12 and first of
23, and finally the second slots of 13 and 23.
-/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Pruning Filter Finset ExpanderMass Repair
open scoped Topology Classical BigOperators

def exchange : Tag → Tag
  | (0,true) => (1,true)
  | (0,false) => (2,true)
  | (1,true) => (0,true)
  | (1,false) => (2,false)
  | (2,true) => (0,false)
  | (2,false) => (1,false)

def toggle (t : Tag) := (t.1,!t.2)

theorem exchange_triangle : ∀ t : Tag,
    toggle (exchange (toggle t)) = exchange (toggle (exchange t)) := by decide

section One
variable {p : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X]
    (P : Atlas p L X)

def label : Fin 3 → Equiv.Perm X
  | 0 => 1
  | 1 => P.glue (0,true)
  | 2 => P.glue (0,false)

def copies (hr : P.rev = exchange) : P.geometry.Copies X where
  index := Equiv.refl _
  flip _ _ := rfl
  label := P.label
  first z := by
    change (P.glue (0,true) z,P.rev (0,true)) = (P.glue (0,true) z,(1,true))
    rw [hr];rfl
  second z := by
    change (P.glue (0,false) z,P.rev (0,false)) = (P.glue (0,false) z,(2,true))
    rw [hr];rfl

theorem malformed (hr : P.rev = exchange) (x : X) (t : Tag) (he : P.erased (x,t)) :
    ∃ u, P.glue u x ≠ x := by
  by_contra! h
  have hs (u : Tag) : P.swap (x,u) = (x,P.rev u) := Prod.ext (h u) rfl
  have ht (u : Tag) : flip X (x,u) = (x,toggle u) := rfl
  apply he
  rw [ht,hs,ht,hs,ht,hs,hr,exchange_triangle]

theorem mask_le [Fintype X] (hr : P.rev = exchange) :
    P.geometry.error ≤ density {x | ∃ u, P.glue u x ≠ x} := by
  change (𝔼 i : (X × Tag), ind (P.erased i)) ≤ _
  rw [← Corners.ChamberSlots.avg_ind,← univ_product_univ,expect_product]
  apply expect_le_expect
  intro x _
  apply expect_le univ_nonempty
  intro t _
  exact ind_mono (P.malformed hr x t)

end One

variable {p : ℕ} [Fact p.Prime] {L X : ℕ → Type} [∀ n, Group (L n)]
    [∀ n, Fintype (X n)] [∀ n, MulAction (L n) (X n)]
    (P : ∀ n, Atlas p (L n) (X n))

theorem mask_limit (hr : ∀ n, (P n).rev = exchange)
    (hg : ∀ u, Tendsto (fun n => density {x | (P n).glue u x ≠ x}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).geometry.error) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => expect_nonneg fun _ _ => (ind_mem _).1)
    (fun n => (P n).mask_le (hr n)) ?_
  exact vanishing_union _ (fun n u => {x | (P n).glue u x ≠ x}) (fun _ _ h => h) hg

theorem label_limit
    (hg : ∀ u, Tendsto (fun n => density {x | (P n).glue u x ≠ x}) atTop (𝓝 0))
    (i : Fin 3) : Tendsto (fun n => density {x | (P n).label i x ≠ x}) atTop (𝓝 0) := by
  fin_cases i
  · simp [label,density,points]
  · exact hg (0,true)
  · exact hg (0,false)

end LinearTest.PanelRepair.Atlas
