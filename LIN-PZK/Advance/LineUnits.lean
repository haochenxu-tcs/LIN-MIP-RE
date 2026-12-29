import Advance.LineRel
import Advance.LineLoss

/-! # Coherent units with a uniform rectangular approximation

The same representative is used across each component. All norm bounds
are uniform in the number of blocks and in the size of every component.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}

variable {E : I → Matrix n n ℂ} {t : Finset I} {r : I → I → Prop}
  {o : I → I} {U W : I → Matrix n n ℂ}


omit [Fintype I] in
theorem Anchored.unit_approx (v : J → unitaryGroup n ℂ) (b : ℕ)
    (h : Anchored E t (lazyMatrix v ^ b) ρ (linked E t (lazyMatrix v ^ b) ρ) o U)
    (hr : 0 < ρ) (hs : ρ ≤ 1)
    (hE : ∀ i, Projection (E i)) (hn : ∀ i, 0 < (E i).trace.re)
    (hb : ∀ i j A, (lazyMatrix v ^ b) (E i*A*E j)=E i*(lazyMatrix v ^ b) A*E j)
    (hstrip : ∀ i ∈ t, ∀ j ∈ t, Strip (lazyMatrix v ^ b) ρ (E i) (E j))
    (hline : ∀ i j, HighLine (lazyMatrix v ^ b) ρ (E i) (E j))
    (i : I) (hi : i ∈ t) (j : I) (hj : j ∈ t)
    (A : Matrix n n ℂ) (hL : E i*A=A) (hR : A*E j=A) :
    ‖(lazyMatrix v ^ b) A -
      lineProjection (unitBlock (linked E t (lazyMatrix v ^ b) ρ) U i j) A‖ ≤
      Real.sqrt (100000*ρ) * ‖A‖ := by
  let F := lazyMatrix v ^ b
  let r := linked E t F ρ
  let W := unitBlock r U i j
  have hret (i j : I) (h' : r i j) : i ∈ t ∧ j ∈ t := ⟨h'.1,h'.2.1⟩
  have hst := hstrip i hi j hj
  by_cases hij : r i j
  · obtain ⟨V,a,h1,h2,h3,h4,h5⟩ := hij.2.2
    have hV := high_line_norm (power_channel v b) (hE i) (hb i j) hr.le hs hst (hline i j)
      h1 h2 h3 h4 h5
    have hw : W ≠ 0 := by
      have hpos : 0 < ‖W‖^2 := (hn _).trans_eq (h.block_square hE hret hij).symm
      intro hz
      rw [hz,norm_zero] at hpos
      norm_num at hpos
    exact replace_line_norm hr.le hs h3 hw (h.block_left hret i j)
      (h.block_right hE hret i j) (h.block_edit v b hE hret hij) hV hL hR
  · have hno : ¬ HighPair F ρ (E i) (E j) := fun h' => hij ⟨hi,hj,h'⟩
    have h0 := unrelated_small (power_channel v b) (hE i) (hb i j) hr.le hst hno A hL hR
    have hz : lineProjection W A=0 := by
      unfold W lineProjection
      rw [block_zero hij,smul_zero]
    change ‖F A-lineProjection W A‖ ≤ _
    rw [hz,sub_zero]
    exact h0.trans (mul_le_mul_of_nonneg_right (line_delta_ge hr.le hs) (norm_nonneg _))

theorem rectangular_units (v : J → unitaryGroup n ℂ) (b : ℕ)
    (h : RectangularLines (lazyMatrix v ^ b) ρ) (hr : 0 < ρ) (hs : ρ ≤ 1/1024) :
    ∃ (I : Type) (_ : Fintype I) (E : I → Matrix n n ℂ) (t : Finset I)
      (R : I → I → Prop) (W : I → I → Matrix n n ℂ),
      (∀ i, Projection (E i)) ∧ (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∑ i, E i) = 1 ∧ (1-∑ i ∈ t, E i).trace.re ≤ 8*ρ^2 * Fintype.card n ∧
      InexactUnits E t (lazyMatrix v ^ b) (Real.sqrt (100000*ρ)) R W := by
  obtain ⟨I,hI,E,t,hE,hn,ho,hu,hb,_,ht,hstrip,hline,hc⟩ := h
  let F := lazyMatrix v ^ b
  let r := linked E t F ρ
  have hf := power_channel v b
  have hp (i) := zero_lt_one.trans_le ((hE i).tr_ge_one (hn i))
  have hret (i j : I) (h : r i j) : i ∈ t ∧ j ∈ t := ⟨h.1,h.2.1⟩
  have hre : ∀ i ∈ t, r i i := linked_refl hf hE hn hb hr.le
  have hsym : ∀ i j, r i j → r j i := linked_symm hf hE
  have hst : ∀ i ∈ t, ∀ j ∈ t, Strip F ρ (E i) (E j) := hstrip
  have htr := linked_trans v b hr hs hE hp hb hc hst
  obtain ⟨o,U,hU⟩ := anchor_walk v b hr hs hE hn hb hc hst
  have hs' : ρ ≤ 1 := by linarith only [hs]
  exact ⟨I,hI,E,t,r,unitBlock r U,hE,ho,hu,ht,
    hb,hret,hre,fun _ _ hij => Anchored.block_zero hij U,
    hU.block_left hret,hU.block_right hE hret,Anchored.block_adjoint hsym U,
    fun _ _ _ hij hjk => hU.block_mul hret htr hij hjk,
    hU.block_loss hE hu hret hre ht hr.le hs',
    hU.unit_approx v b hr hs' hE hp hb hst hline⟩

end LinearTest.Internal.Improvement
