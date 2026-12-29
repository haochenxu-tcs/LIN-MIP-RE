import LinearTest.RepairStarDistance
import LinearTest.StarSpectral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Lemma 4.1 in the panel coordinates of the manuscript

The row and line restrictions below use ordinary linear maps plus a
constant. A node is a whole row or a whole line. Its loss indicator is
one if any entry of its view is wrong. Uniformly sampling the side first
is important even when the sides have very different cardinalities.
-/
noncomputable section
namespace LinearTest.Star
open Finset Repair
open scoped BigOperators Classical

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def AffineWord (f : V → ZMod p) : Prop :=
  ∃ (L : V →ₗ[ZMod p] ZMod p) (c : ZMod p), ∀ x, f x = L x + c

def RowWords (F : W V p → ZMod p) : Prop :=
  ∀ y z, AffineWord (fun x => F (x,y,z))

def LineWords (F : W V p → ZMod p) : Prop :=
  ∀ x u, AffineWord (fun y => F (x,y,u+y • x))

def Mixed (F : W V p → ZMod p) := RowWords F ∧ LineWords F

theorem affine_of_diff (f : V → ZMod p)
    (h : ∀ a b, f (a+b)-f a-f b+f 0 = 0) : AffineWord f := by
  let d : V →+ ZMod p := {
    toFun := fun a => f a - f 0
    map_zero' := sub_self _
    map_add' := by
      intro a b
      linear_combination h a b }
  exact ⟨d.toZModLinearMap p,f 0,fun _ => (sub_add_cancel _ _).symm⟩

variable {F : W V p → ZMod p}

theorem row_iff : Row F ↔ RowWords F := by
  constructor
  · intro h y z
    apply affine_of_diff
    intro a b
    simpa only [row,zero_add] using row_affine h (0,y,z) a b
  · rintro h a b ⟨x,y,z⟩
    obtain ⟨L,c,hL⟩ := h y z
    simp only [row,hL,map_add]
    abel

theorem line_iff : Line F ↔ LineWords F := by
  constructor
  · intro h x u
    apply affine_of_diff
    intro a b
    simpa only [line,zero_add] using line_affine h (x,0,u) a b
  · rintro h a b ⟨x,y,z⟩
    obtain ⟨L,c,hL⟩ := h x (z-y • x)
    dsimp only at hL
    have he (t : ZMod p) : F (x,y+t,z+t • x) = L (y+t) + c := by
      rw [← hL,add_smul,← add_assoc,sub_add_cancel]
    have h₀ : F (x,y,z) = L y + c := by simpa using he 0
    simp only [line,add_assoc,← add_smul,he,h₀,map_add]
    abel

variable [Fintype V]

def nodeLoss (X Y Q : W V p → ZMod p) : ℝ :=
  ((𝔼 y, 𝔼 z, ind (∃ x, X (x,y,z) ≠ Q (x,y,z))) +
   (𝔼 x, 𝔼 u, ind (∃ y, Y (x,y,u+y • x) ≠ Q (x,y,u+y • x))))/2

theorem node_loss (X Y Q : W V p → ZMod p) :
    nodeLoss X Y Q = ((𝔼 w, rowLoss X Q w) + (𝔼 w, lineLoss Y Q w))/2 := by
  have hr (x : V) (y : ZMod p) (z : V) :
      rowLoss X Q (x,y,z) = ind (∃ a, X (a,y,z) ≠ Q (a,y,z)) := by
    unfold rowLoss
    apply congrArg ind
    apply propext
    constructor
    · rintro ⟨a,h⟩
      exact ⟨x+a,h⟩
    · rintro ⟨a,h⟩
      exact ⟨a-x,by simpa [row] using h⟩
  have hl (x : V) (y : ZMod p) (u : V) :
      lineLoss Y Q (x,y,u+y • x) =
      ind (∃ b, Y (x,b,u+b • x) ≠ Q (x,b,u+b • x)) := by
    unfold lineLoss
    apply congrArg ind
    apply propext
    constructor
    · rintro ⟨b,h⟩
      exact ⟨y+b,by simpa only [line,add_assoc,add_smul] using h⟩
    · rintro ⟨b,h⟩
      refine ⟨b-y,?_⟩
      simpa only [line,add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,add_sub_assoc,
        add_sub_cancel,← add_smul,add_assoc] using h
  rw [nodeLoss,reindex (lineLoss Y Q),← univ_product_univ,expect_product]
  simp_rw [hl]
  simp only [expect_const univ_nonempty]
  have hr' (x : V) : (𝔼 a : ZMod p × V, rowLoss X Q (x,a)) =
      (𝔼 y, 𝔼 z, ind (∃ a, X (a,y,z) ≠ Q (a,y,z))) := by
    rw [← univ_product_univ,expect_product]
    simp_rw [hr]
  simp only [hr',expect_const univ_nonempty]

/-- P Lemma 4.1, with explicit constants uniform in m as well as p. -/
theorem mixed_star (m : ℕ) (hm : 1 ≤ m) :
    ∃ B t₀ : ℝ, 1 ≤ B ∧ 0 < t₀ ∧
    ∀ (p : ℕ) [Fact p.Prime], 12 < p →
      (∀ X Y : W (Fin m → ZMod p) p → ZMod p, RowWords X → LineWords Y →
        cost (X-Y) < t₀ → ∃ Q, Mixed Q ∧ nodeLoss X Y Q ≤ B * cost (X-Y) ^ (1/3:ℝ)) ∧
      (∀ Q : W (Fin m → ZMod p) p → ZMod p, Mixed Q → Q ≠ 0 →
        1 - (5*(m:ℝ)+1)/(p:ℝ) ≤ cost Q) := by
  refine ⟨150000000001,1/10^12,by norm_num,by norm_num,?_⟩
  intro p _ hp
  constructor
  · intro X Y hx hy ht
    obtain ⟨Q,hr,hl,hd⟩ := panel_agreement hp (row_iff.mpr hx) (line_iff.mpr hy) ht
    refine ⟨Q,⟨row_iff.mp hr,line_iff.mp hl⟩,?_⟩
    rw [node_loss]
    apply hd.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa using Real.rpow_le_rpow_of_exponent_ge' (cost_nn (X-Y))
      (show cost (X-Y) ≤ 1 by linarith) (show (0:ℝ) ≤ 1/3 by norm_num)
      (show (1/3:ℝ) ≤ 1 by norm_num)
  · intro Q hQ hn
    apply le_trans _ (star_distance (row_iff.mpr hQ.1) (line_iff.mpr hQ.2) hn)
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) _

end LinearTest.Star
