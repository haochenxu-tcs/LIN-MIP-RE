import LinearTest.RepairRetain
import LinearTest.StarFaithful

/-!
# Torsor coordinates and the actual endpoint panel code

Each panel is given one coordinate system. On either endpoint the
coordinate in the star differs by a linear change and translation.
The code consists of restrictions of affine functions in this shared
coordinate. We prove that both endpoint descriptions give this code.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star
open scoped BigOperators Classical

variable {p : ℕ} [Fact p.Prime]

structure Frame (p : ℕ) [Fact p.Prime] (T : Type) where
  D : Type
  [add : AddCommGroup D]
  [modu : Module (ZMod p) D]
  coord : T → D

attribute [instance] Frame.add Frame.modu

variable {T U : Type} [AddCommGroup U] [Module (ZMod p) U]

namespace Frame
variable (A : Frame p T) (s : T → Prop)

def restricted : Submodule (ZMod p) (T → ZMod p) where
  carrier := {a | ∃ f, AffineWord f ∧ ∀ t, s t → f (A.coord t) = a t}
  zero_mem' := ⟨0,⟨0,0,by simp⟩,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f,⟨L,c,hf⟩,h⟩ ⟨g,⟨M,d,hg⟩,h'⟩
    refine ⟨f+g,⟨L+M,c+d,?_⟩,fun t ht => ?_⟩
    · intro x
      simp only [Pi.add_apply,LinearMap.add_apply,hf,hg]
      abel
    · simp only [Pi.add_apply,h _ ht,h' _ ht]
  smul_mem' := by
    rintro r a ⟨f,⟨L,c,hf⟩,h⟩
    refine ⟨r • f,⟨r • L,r*c,?_⟩,fun t ht => ?_⟩
    · intro x
      simp [hf,mul_add]
    · simp only [Pi.smul_apply,h _ ht]

theorem transport (e : A.D ≃ₗ[ZMod p] U) (b : U) {f : A.D → ZMod p} (hf : AffineWord f) :
    ∃ g : U → ZMod p, AffineWord g ∧ ∀ x, g (e x + b) = f x := by
  obtain ⟨L,c,h⟩ := hf
  let M := L.comp e.symm.toLinearMap
  refine ⟨fun u => M u + (c-M b),⟨M,c-M b,fun _ => rfl⟩,?_⟩
  intro x
  simp only [h,map_add]
  have he : M (e x) = L x := by simp [M]
  rw [he]
  abel

theorem pull (e : A.D ≃ₗ[ZMod p] U) (b : U) {g : U → ZMod p} (hg : AffineWord g) :
    AffineWord (fun x => g (e x + b)) := by
  obtain ⟨L,c,h⟩ := hg
  exact ⟨L.comp e.toLinearMap,L b+c,fun x => by simp [h,add_assoc]⟩

end Frame

variable {F V E : Type} [Fintype F] (G : Flags F V E T)
variable (R : E → Frame p T)

def onEdge (e : E) (t : T) : Prop := ∃ i, G.edge i = e ∧ G.tri i = t
def panels (e : E) := (R e).restricted (G.onEdge e)

omit [Fintype F] in
theorem panels_reverse (hr : ∀ i, R (G.edge (G.swap i)) = R (G.edge i)) (i : F) :
    G.panels R (G.edge (G.swap i)) = G.panels R (G.edge i) := by
  have h (i : F) (t : T) (ht : G.onEdge (G.edge i) t) : G.onEdge (G.edge (G.swap i)) t := by
    obtain ⟨j,hj,rfl⟩ := ht
    exact ⟨G.swap j,G.edge_swap hj,G.tri_swap j⟩
  have he : G.onEdge (G.edge (G.swap i)) = G.onEdge (G.edge i) := by
    funext t
    exact propext ⟨fun ht => by simpa using h (G.swap i) t ht,h i t⟩
  unfold panels
  rw [hr,he]

variable {G R} {v : V} [Fintype U]
namespace Site
variable (S : G.Site v p U)

def Fits (R : E → Frame p T) : Prop :=
  ∀ i ∈ G.star v,
    (G.side i = 1 → ∃ (e : (R (G.edge i)).D ≃ₗ[ZMod p] U) (b : U),
      ∀ j, G.edge j = G.edge i → (S.θ j).1 = e ((R (G.edge i)).coord (G.tri j)) + b) ∧
    (G.side i ≠ 1 → ∃ (e : (R (G.edge i)).D ≃ₗ[ZMod p] ZMod p) (b : ZMod p),
      ∀ j, G.edge j = G.edge i → (S.θ j).2.1 = e ((R (G.edge i)).coord (G.tri j)) + b)

theorem panel_model (h : S.Fits R) : S.chart.PanelModel (G.panels R) := by
  intro i hi a
  let A := R (G.edge i)
  change (∃ f, AffineWord f ∧ ∀ t, G.onEdge (G.edge i) t → f (A.coord t) = a t) ↔
    ∃ X : W U p → ZMod p, (if G.side i = 1 then Row X else Line X) ∧
      ∀ j, G.edge j = G.edge i → X (S.θ j) = a (G.tri j)
  by_cases hs : G.side i = 1
  · obtain ⟨e,b,hb⟩ := (h i hi).1 hs
    simp only [if_pos hs,row_iff]
    constructor
    · rintro ⟨f,hf,ha⟩
      obtain ⟨g,hg,he⟩ := A.transport e b hf
      refine ⟨fun x => g x.1,fun _ _ => hg,?_⟩
      intro j hj
      simp only [hb _ hj]
      exact (he _).trans (ha _ ⟨j,hj,rfl⟩)
    · rintro ⟨X,hX,hx⟩
      let g := fun u => X (u,(S.θ i).2)
      have hg : AffineWord g := hX _ _
      refine ⟨_,A.pull e b hg,?_⟩
      rintro t ⟨j,hj,rfl⟩
      have hj' := G.mem_star.mpr ((G.edge_base hj).trans (G.mem_star.mp hi))
      have he : (S.θ j).2 = (S.θ i).2 := (S.rows j hj' i hi ((G.side_edge hj).trans hs) hs).mp hj
      simp only [g,A,← hb j hj,← he,Prod.mk.eta,hx j hj]
  · obtain ⟨e,b,hb⟩ := (h i hi).2 hs
    simp only [if_neg hs,line_iff]
    constructor
    · rintro ⟨f,hf,ha⟩
      obtain ⟨g,hg,he⟩ := A.transport e b hf
      refine ⟨fun x => g x.2.1,fun _ _ => hg,?_⟩
      intro j hj
      simp only [hb _ hj]
      exact (he _).trans (ha _ ⟨j,hj,rfl⟩)
    · rintro ⟨X,hX,hx⟩
      let u := (S.θ i).2.2 - (S.θ i).2.1 • (S.θ i).1
      let g := fun y => X ((S.θ i).1,y,u + y • (S.θ i).1)
      have hg : AffineWord g := hX _ _
      refine ⟨_,A.pull e b hg,?_⟩
      rintro t ⟨j,hj,rfl⟩
      have hj' := G.mem_star.mpr ((G.edge_base hj).trans (G.mem_star.mp hi))
      have he := (S.lines j hj' i hi (by rwa [G.side_edge hj]) hs).mp hj
      simp only [lkey,Prod.mk.injEq] at he
      have hu : (S.θ j).2.2 - (S.θ j).2.1 • (S.θ j).1 = u := he.2
      simp only [g,A,← hb j hj,← hu,← he.1,sub_add_cancel,Prod.mk.eta,hx j hj]

end Site
end LinearTest.Repair.Flags
