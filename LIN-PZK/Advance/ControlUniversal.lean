import Advance.ControlPacket
import Advance.ControlColumns

/-! A single finite choice of tests works for all integral offsets.
It does not require advance knowledge of the offset set. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom
open scoped Classical Matrix
variable {r : ℕ} {G J D : Type} [Group G] [Fintype J]

def columnTest (z : Fin r × Fin r) : Law r :=
  equalLaw (single (columnName z.1) ++ single (columnName z.2))
    (single (columnName z.2) ++ single (columnName z.1))
    (by simp only [MarkerWord.append,eval_single]
        exact column_true _ _)

def columnList (r : ℕ) : ChartList r := Finset.univ.image columnTest

def allTests (σ : J → Shape r) : ChartList r := tests σ ∅ ∪ columnList r

def addTests (σ : J → Shape r) (P : Relators r J D) : Relators r J D :=
  {P with chart := allTests σ ∪ P.chart}

theorem hasTests (σ : J → Shape r) (P : Relators r J D) :
    allTests σ ⊆ (addTests σ P).chart := Finset.subset_union_left

theorem keepsTests (σ : J → Shape r) (P : Relators r J D) :
    P.chart ⊆ (addTests σ P).chart := Finset.subset_union_right

variable {u : Controls r → G} {σ : J → Shape r}

theorem column_comm (h : Satisfies u (columnList r)) (i j : Fin r) :
    Commute (columnGen u i) (columnGen u j) := by
  have hm : columnTest (i,j) ∈ columnList r := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he := h.equal hm
  simp only [MarkerWord.append,eval_single] at he
  exact he

theorem every_offset (h : Satisfies u (allTests σ)) (z : Lattice r) :
    word (orient u) (move z) = shifts (letter u) z := by
  have hc : Satisfies u (commuteList r) := h.mono
    (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have hd : Satisfies u (columnList r) := h.mono Finset.subset_union_right
  rw [move_eq]
  apply extend_relation _ _ _ (column_comm hd) (letter_pair hc)
  · intro x y
    apply Commute.symm
    apply shifts_comm
    intro i
    exact (shifts_comm _ _ _ (fun j => letter_central hc j (columnName i))).symm
  · intro i
    have he := move_eq u (axis i)
    rw [shifts_axis] at he
    exact he.symm

theorem certify_all (h : Satisfies u (allTests σ)) (F : Finset (Lattice r)) :
    Certified σ F u := by
  have h0 : Satisfies u (tests σ ∅) := h.mono Finset.subset_union_left
  have c := certify h0
  exact ⟨c.nativeT,c.guardT,c.zero,c.add,c.axis_eq,c.central,c.subgroup,c.kernel,
    fun z _ => every_offset h z⟩

end LinearTest.Hon.Generate.Center
