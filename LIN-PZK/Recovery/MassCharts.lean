import Recovery.MassDiagonal
import LinearTest.StarCore

/-!
# Pair-star coordinates on a repaired auxiliary product

A single regular-model chart W ≃ H yields charts at every vertex of
a free A × H space. Auxiliary translations preserve the coordinates
exactly. The vertex map is the orbit map for the H-subaction.
-/
noncomputable section
namespace LinearTest.PanelRepair.Free
open Star
open scoped Classical

variable {A H X W' : Type} [Group A] [Group H] (P : Free (A × H) X)

abbrev Vertex := A × (↥P.Classes)

def chart (e : W' ≃ H) : P.Vertex × W' ≃ X where
  toFun u := P.coords ((u.1.1,e u.2),u.1.2)
  invFun x := (((P.coords.symm x).1.1,(P.coords.symm x).2),e.symm (P.coords.symm x).1.2)
  left_inv := by rintro ⟨⟨a,c⟩,w⟩; simp
  right_inv := by intro x; simp

def push (a : A) (v : P.Vertex) : P.Vertex := (a*v.1,v.2)

theorem push_free (v : P.Vertex) : Function.Injective (fun a => P.push a v) :=
  fun _ _ h => mul_right_cancel (congrArg Prod.fst h)

theorem auxiliary (e : W' ≃ H) (a : A) (v : P.Vertex) (w : W') :
    P.act (a,1) (P.chart e (v,w)) = P.chart e (P.push a v,w) := by
  change P.act (a,1) (P.coords ((v.1,e w),v.2)) = P.coords ((a*v.1,e w),v.2)
  rw [P.coords_act]
  simp

theorem action (e : W' ≃ H) (h : H) (v : P.Vertex) (w z : W')
    (hz : e z = h * e w) :
    P.act (1,h) (P.chart e (v,w)) = P.chart e (v,z) := by
  change P.act (1,h) (P.coords ((v.1,e w),v.2)) = P.coords ((v.1,e z),v.2)
  rw [P.coords_act,hz]
  simp

theorem same_vertex (e : W' ≃ H) (x y : X) :
    ((P.chart e).symm x).1 = ((P.chart e).symm y).1 ↔ ∃ h, P.act (1,h) x = y := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (P.chart e).surjective x
  obtain ⟨⟨v',z⟩,rfl⟩ := (P.chart e).surjective y
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  constructor
  · intro h
    change v = v' at h
    subst v'
    exact ⟨e z*(e w)⁻¹,P.action e _ _ _ _ (by rw [inv_mul_cancel_right])⟩
  · rintro ⟨h,hh⟩
    obtain ⟨u,hu⟩ := e.surjective (h*e w)
    rw [P.action e h v w u hu] at hh
    exact (Prod.mk.inj ((P.chart e).injective hh)).1

variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

theorem translations (e : W U p ≃ H) (r : U → H) (l : ZMod p → H)
    (hr : ∀ d w, e (row d w) = r d * e w)
    (hl : ∀ d w, e (line d w) = l d * e w) (v : P.Vertex) (w : W U p) :
    (∀ d, P.act (1,r d) (P.chart e (v,w)) = P.chart e (v,row d w)) ∧
    (∀ d, P.act (1,l d) (P.chart e (v,w)) = P.chart e (v,line d w)) :=
  ⟨fun d => P.action e _ _ _ _ (hr d w),fun d => P.action e _ _ _ _ (hl d w)⟩

end LinearTest.PanelRepair.Free
