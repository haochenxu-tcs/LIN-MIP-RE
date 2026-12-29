import LinearTest.RepairAsymptotic
import LinearTest.StarCounts

/-!
# Affine panel and gluing errors in the original incidence measure

The original corner data may have different widths at different
vertices. Each flag reads its vertex's word in the supplied torsor
coordinates. Its test is affineness of that whole row or whole line.
-/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Pruning
open scoped BigOperators Classical

structure Source (p : ℕ) [Fact p.Prime] where
  F : Type
  V : Type
  E : Type
  [finF : Fintype F]
  [finV : Fintype V]
  [nonemp : Nonempty F]
  H : Corners F V E
  U : V → Type
  [add : ∀ v, AddCommGroup (U v)]
  [modu : ∀ v, Module (ZMod p) (U v)]
  [finU : ∀ v, Fintype (U v)]
  C : ∀ v, H.Original v p (U v)

namespace Source
attribute [instance] finF finV nonemp add modu finU
variable {p : ℕ} [Fact p.Prime]
variable (A : Source p)

abbrev Input := ∀ v, W (A.U v) p → ZMod p

def evaluate {K : Type} (f : ∀ v, Bool → W (A.U v) p → K) (i : A.F) : K :=
  let v := A.H.base i
  let a := (A.C v).index.symm ⟨i,A.H.mem_star.mpr rfl⟩
  f v a.1 a.2

theorem evaluate_at {K : Type} (f : ∀ v, Bool → W (A.U v) p → K) (v : A.V)
    (s : Bool) (x : W (A.U v) p) :
    A.evaluate f ((A.C v).index (s,x)) = f v s x := by
  have h (v : A.V) (i : A.F) (hi : i ∈ A.H.star v) :
      A.evaluate f i = f v ((A.C v).index.symm ⟨i,hi⟩).1 ((A.C v).index.symm ⟨i,hi⟩).2 := by
    have he := A.H.mem_star.mp hi
    subst v
    rfl
  rw [h v _ ((A.C v).index (s,x)).property]
  simp

variable (X : A.Input)

def value := A.evaluate (fun v _ w => X v w)

def tested (v : A.V) (s : Bool) (w : W (A.U v) p) : ℝ :=
  if s then ind (¬AffineWord (fun x => X v (x,w.2))) else
    ind (¬AffineWord (fun y => X v (w.1,y,w.2.2-w.2.1 • w.1+y • w.1)))

def panelRate := 𝔼 i, A.evaluate (A.tested X) i

def glueRate := 𝔼 i, ind (A.value X i ≠ A.value X (A.H.swap i))

theorem panel_point (v : A.V) :
    A.H.avg v (A.evaluate (A.tested X)) = panelTest (X v) := by
  rw [(A.C v).average]
  simp only [Corners.Original.read,evaluate_at,tested,if_true,Bool.false_eq_true,if_false,
    panelTest,violations,expect_add_distrib]

theorem panel_eq : A.panelRate X = 𝔼 i, panelTest (X (A.H.base i)) := by
  unfold panelRate
  rw [← Corners.condition A.H.base]
  exact expect_congr rfl fun i _ => A.panel_point X (A.H.base i)

theorem panel_nn : 0 ≤ A.panelRate X := by
  rw [A.panel_eq]
  exact expect_nonneg fun _ _ => panelTest_nn _

end Source

section Transport
variable {p : ℕ} [Fact p.Prime] {U V : Type}
    [AddCommGroup U] [AddCommGroup V] [Module (ZMod p) U] [Module (ZMod p) V]

def move (e : U ≃ₗ[ZMod p] V) : W U p ≃ W V p :=
  e.toEquiv.prodCongr ((Equiv.refl (ZMod p)).prodCongr e.toEquiv)

theorem panel_move [Fintype U] [Fintype V] (e : U ≃ₗ[ZMod p] V) (X : W V p → ZMod p) :
    panelTest (X ∘ move e) ≤ panelTest X := by
  have h (w : W U p) : violations (X ∘ move e) w ≤ violations X (move e w) := by
    apply add_le_add
    · apply ind_mono
      intro hn ha
      apply hn
      obtain ⟨L,c,he⟩ := ha
      exact ⟨L.comp e.toLinearMap,c,fun x => he (e x)⟩
    · apply ind_mono
      intro hn ha
      apply hn
      change AffineWord (fun y => X (e w.1,y,e (w.2.2-w.2.1 • w.1+y • w.1)))
      simp only [map_add,map_sub,map_smul]
      exact ha
  have he : (𝔼 w, violations X (move e w)) = 𝔼 w, violations X w :=
    Fintype.expect_equiv (move e) _ _ fun _ => rfl
  unfold panelTest
  rw [← he]
  exact div_le_div_of_nonneg_right (expect_le_expect fun _ _ => h _) (by norm_num)

end Transport
end LinearTest.Repair
