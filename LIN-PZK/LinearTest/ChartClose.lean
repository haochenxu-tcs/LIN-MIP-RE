import LinearTest.GraphImprovement
import LinearTest.ChartBasis
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Normalized Hamming convergence and exact equality of separated labels -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset
open scoped Topology Classical

variable {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
variable {a b c e : ∀ i, Perm (X i)}

def Close (l : Filter ℕ) (a b : ∀ i, Perm (X i)) :=
  Tendsto (fun i => d (a i) (b i)) l (𝓝 0)

theorem close_bound {ε : ℕ → ℝ} (hε : Tendsto ε l (𝓝 0))
    (h : ∀ i, d (a i) (b i) ≤ ε i) : Close l a b :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun _ => invariant.nonneg ..) h

theorem Close.symm (h : Close l a b) : Close l b a := by
  unfold Close at *
  simpa only [invariant.symm] using h

theorem Close.trans (h : Close l a b) (h' : Close l b c) : Close l a c :=
  close_bound (by simpa only [add_zero] using Tendsto.add h h')
    fun _ => invariant.triangle _ _ _

theorem Close.mul (h : Close l a b) (h' : Close l c e) :
    Close l (fun i => a i * c i) (fun i => b i * e i) :=
  close_bound (by simpa only [add_zero] using Tendsto.add h h') fun _ => invariant.mul .. 

theorem Close.inv (h : Close l a b) : Close l (fun i => (a i)⁻¹) (fun i => (b i)⁻¹) := by
  unfold Close at *
  simpa only [invariant.inv] using h

theorem Close.cancel (h : Close l (fun i => a i * c i) (fun i => b i * c i)) :
    Close l a b := by
  unfold Close at *
  simpa only [invariant.right] using h

theorem Close.eventual (h : ∀ᶠ i in l, a i = b i) : Close l a b := by
  unfold Close
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  exact (d_eq_zero.mpr hi).symm

theorem Close.mono {z : ℕ → ℝ} (h : Close l a b)
    (hz : Tendsto z l (𝓝 1)) {A : ℕ → Prop} (ha : ∀ i, ¬ A i → z i ≤ d (a i) (b i)) :
    ∀ᶠ i in l, A i := by
  have ht : Tendsto (fun i => d (a i) (b i)) l (𝓝 0) := h
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hz.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with i hi hj
  exact by_contra fun he => not_le.mpr (lt_trans hi hj) (ha i he)

theorem one_close (h : Close l (fun i => a i * a i) a) :
    Close l a (fun _ => 1) := by
  apply Close.cancel (c := a)
  simpa only [one_mul] using h

variable {G : Type} [AddCommGroup G] {U V : G → ∀ i, Perm (X i)}

def Approx (l : Filter ℕ) (Z : G → ∀ i, Perm (X i)) :=
  ∀ a b, Close l (Z (a+b)) (fun i => Z a i * Z b i)

theorem Approx.zero (h : Approx l U) : Close l (U 0) (fun _ => 1) :=
  one_close (by simpa only [add_zero] using (h 0 0).symm)

theorem agree_group (hU : Approx l U) (hV : Approx l V) :
    ∃ D : AddSubgroup G, ∀ x, x ∈ D ↔ Close l (U x) (V x) := by
  refine ⟨{ carrier := {x | Close l (U x) (V x)}
            zero_mem' := hU.zero.trans hV.zero.symm
            add_mem' := fun {x y} hx hy => (hU x y).trans ((Close.mul hx hy).trans (hV x y).symm)
            neg_mem' := ?_},fun _ => Iff.rfl⟩
  intro x hx
  have hn (Z : G → ∀ i, Perm (X i)) (hz : Approx l Z) :
      Close l (Z (-x)) (fun i => (Z x i)⁻¹) := by
    apply Close.cancel (c := Z x)
    simp only [inv_mul_cancel]
    exact (hz _ _).symm.trans (by rw [neg_add_cancel]; exact hz.zero)
  exact (hn _ hU).trans ((Close.inv hx).trans (hn _ hV).symm)

theorem agree_fixed {r : ℕ} {P Q : (Fin r → ℤ) → ∀ i, Perm (X i)}
    (hP : Approx l P) (hQ : Approx l Q) (ha : ∀ j, Close l (P (axis j)) (Q (axis j))) :
    ∀ z, Close l (P z) (Q z) := by
  obtain ⟨D,hD⟩ := agree_group hP hQ
  intro z
  apply (hD z).mp
  rw [← axis_expand z]
  exact AddSubgroup.sum_mem _ fun j _ => D.zsmul_mem ((hD _).mpr (ha j)) _

end LinearTest.ChartsRecovery
