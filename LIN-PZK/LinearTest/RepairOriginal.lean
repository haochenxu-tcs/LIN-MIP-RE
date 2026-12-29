import LinearTest.StarPrune
import LinearTest.StarSpectral

/-!
# The two-orientation estimate on the original corners

No triangle closure is needed here. A star is indexed by a side and
a chamber. Flip changes only the side. The edge label is constant
along the corresponding row or line. These properties already imply
the local estimate used in the pruning argument.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Star
open scoped BigOperators Classical
variable {F V E : Type} [Fintype F]
variable (G : Corners F V E) (v : V) (p : ℕ) [Fact p.Prime]
  (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Fintype U]

structure Original where
  index : Bool × W U p ≃ ↥(G.star v)
  flip : ∀ s x, G.flip (index (s,x)) = index (!s,x)
  rows : ∀ a x, G.edge (index (true,row a x)) = G.edge (index (true,x))
  lines : ∀ b x, G.edge (index (false,line b x)) = G.edge (index (false,x))

variable {G v p U} {γ : ℝ}

namespace Original
variable (C : G.Original v p U)

def read (f : F → ℝ) (s : Bool) (x : W U p) := f (C.index (s,x))

theorem average (f : F → ℝ) : G.avg v f =
    ((𝔼 x, C.read f true x) + (𝔼 x, C.read f false x))/2 := by
  have hsum : (∑ x, f (C.index x)) = ∑ i ∈ G.star v, f i := by
    refine sum_bij (fun x _ => (C.index x).val) (fun x _ => (C.index x).property)
      (fun _ _ _ _ h => C.index.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
    intro i hi
    exact ⟨C.index.symm ⟨i,hi⟩,mem_univ _,by simp⟩
  have hc : (G.star v).card = 2 * Fintype.card (W U p) := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool] using (Fintype.card_congr C.index).symm
  unfold avg read
  rw [expect_eq_sum_div_card,← hsum,hc,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  push_cast
  ring

theorem oriented (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2)
    (f g : F → ℝ) (hf : ∀ i j, G.edge i = G.edge j → f i = f j)
    (hg' : ∀ i j, G.edge i = G.edge j → g i = g j) :
    (𝔼 x, C.read f true x * C.read g false x) ≤
      (𝔼 x, C.read f true x) * (𝔼 x, C.read g false x) +
      γ/2 * ((𝔼 x, (C.read f true x)^2) + (𝔼 x, (C.read g false x)^2)) := by
  let X := C.read f true
  let Y := C.read g false
  let a := 𝔼 x, X x
  have hX : OnRows (fun x => X x - a) := fun b x => congrArg (· - a) (hf _ _ (C.rows b x))
  have hY : OnLines Y := fun b x => hg' _ _ (C.lines b x)
  have h := centered_cross hg hp hX hY (by rw [expect_sub_distrib,Fintype.expect_const,sub_self])
  simp only [sub_sq,sub_mul,expect_add_distrib,expect_sub_distrib,
    ← mul_expect,← expect_mul,Fintype.expect_const] at h
  have ha := mul_nonneg hg.le (sq_nonneg a)
  unfold a X Y at *
  linarith only [h,ha]

include C in
theorem mixed (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2)
    (f g : F → ℝ) (hf : ∀ i j, G.edge i = G.edge j → f i = f j)
    (hg' : ∀ i j, G.edge i = G.edge j → g i = g j)
    (hn : ∀ i, 0 ≤ f i) (hn' : ∀ i, 0 ≤ g i) :
    G.avg v (fun i => f i * g (G.flip i)) ≤ 2 * (G.avg v f * G.avg v g) +
    (γ/2) * (G.avg v (fun i => (f i)^2) + G.avg v (fun i => (g i)^2)) := by
  have h₁ := C.oriented hg hp f g hf hg'
  have h₂ := C.oriented hg hp g f hg' hf
  have hn₀ (s : Bool) : 0 ≤ (𝔼 x, C.read f s x) * (𝔼 x, C.read g s x) :=
    mul_nonneg (expect_nonneg fun _ _ => hn _) (expect_nonneg fun _ _ => hn' _)
  simp only [C.average,read,C.flip,Bool.not_true,Bool.not_false] at h₁ h₂ hn₀ ⊢
  simp only [mul_comm (g _)] at h₂
  linarith only [h₁,h₂,hn₀ true,hn₀ false]

end Original

theorem cross_of_original (G : Corners F V E) (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2)
    (h : ∀ v, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty (G.Original v p U)) : G.Cross γ := by
  intro v
  obtain ⟨U,a,m,f,⟨C⟩⟩ := h v
  exact C.mixed hg hp

end LinearTest.Pruning.Corners
