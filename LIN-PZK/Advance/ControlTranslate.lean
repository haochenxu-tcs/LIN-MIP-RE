import Advance.ControlLattice

/-! Ground coordinate powers and guard witnesses in the honest matrix action. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom
open scoped Classical Matrix
variable {r : ℕ} {G : Type} [Group G]

theorem shifts_unique (a : Fin r → G) (h : ∀ i j, Commute (a i) (a j))
    (f : Lattice r → G) (hf : ∀ x y, f (x+y) = f x * f y)
    (hf0 : f 0 = 1) (he : ∀ i, f (axis i) = a i)
    (z : Lattice r) : shifts a z = f z := by
  let K : AddSubgroup (Lattice r) := {
    carrier := {x | shifts a x = f x}
    zero_mem' := by rw [Set.mem_setOf_eq,shifts_zero,hf0]
    add_mem' := by
      intro x y hx hy
      rw [Set.mem_setOf_eq] at hx hy ⊢
      rw [shifts_add a h,hf,hx,hy]
    neg_mem' := by
      intro x hx
      rw [Set.mem_setOf_eq] at hx ⊢
      apply mul_left_cancel (a:=shifts a x)
      rw [← shifts_add a h,hx,← hf,add_neg_cancel,shifts_zero,hf0] }
  change z ∈ K
  have hu (i : Fin r) : axis i ∈ K := (shifts_axis a i).trans (he i).symm
  rw [← axis_expand z]
  exact K.sum_mem fun j _ => K.zsmul_mem (hu j) _

def integral (z : Lattice r) : ChartGroup r := (Chart.translation 3 z,1)

theorem integral_add (x y : Lattice r) : integral (x+y) = integral x * integral y := by
  apply Prod.ext
  · change Chart.translation 3 (x+y) =
      Chart.blockMul (Chart.translation 3 x) (Chart.translation 3 y)
    apply Chart.Block.ext <;> simp [Chart.blockMul,Chart.translation]
  · exact (one_mul _).symm

theorem integral_central (z : Lattice r) (b : ChartGroup r) : Commute (integral z) b := by
  apply Prod.ext
  · exact (Chart.central b.1 z).symm
  · exact (Commute.one_left _).eq

theorem move_true (z : Lattice r) : word (orient motion) (move z) = integral z := by
  rw [move,rename_eval]
  change word (orient (fun x => groundIncl r (ground r x))) (Draw.translate z) = _
  rw [word_hom,eval_translate]
  rfl

theorem spelling_true (z : Lattice r) : word (orient motion) (spelling z) = integral z := by
  rw [spelling_eval]
  apply shifts_unique _ _ integral integral_add rfl
  · intro i
    exact (move_true _).symm
  · intro i j
    rw [letter,move_true]
    exact integral_central _ _

def basis (s : Shape r) (j : Fin r) : Lattice r := kernelProj s.v s.w (axis j)

theorem basis_path (s : Shape r) (j : Fin r) :
    ∃ w : W (Ground r), word (orient motion) (guardPath s w) = integral (basis s j) := by
  have h : Chart.translation 3 (basis s j) ∈ Chart.stabilizer 3 s.v := by
    apply (Chart.mem_stabilizer _ _).mpr
    exact ⟨kernelProj_mem _ _ s.split _,fun i => show (0 : Fin r → ℤ) ᵥ* s.v = 0 by simp⟩
  exact guards_span s ⟨_,h⟩

end LinearTest.Hon.Generate.Center
