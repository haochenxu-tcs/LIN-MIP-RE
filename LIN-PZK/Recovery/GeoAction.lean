import Recovery.GeoHex

/-! # Equivariance of the decomposition before taking the component cutoff -/
noncomputable section
namespace LinearTest.Repair.Deck
open Finset
open scoped Classical
variable {F V : Type} (D : Deck F V)

structure Auto where
  φ : Equiv.Perm F
  ψ : Equiv.Perm V
  atV : ∀ j, D.atV (φ j) = ψ (D.atV j)
  rev : ∀ j, D.rev (φ j) = φ (D.rev j)
  tip : ∀ j, D.tip (φ j) = φ (D.tip j)
  live : ∀ j, D.live (φ j) ↔ D.live j

namespace Auto
variable {D} (S : D.Auto)

def inv : D.Auto where
  φ := S.φ.symm
  ψ := S.ψ.symm
  atV j := by apply S.ψ.injective; rw [← S.atV,S.φ.apply_symm_apply,S.ψ.apply_symm_apply]
  rev j := by apply S.φ.injective; rw [← S.rev,S.φ.apply_symm_apply,S.φ.apply_symm_apply]
  tip j := by apply S.φ.injective; rw [← S.tip,S.φ.apply_symm_apply,S.φ.apply_symm_apply]
  live j := by rw [← S.live (S.φ.symm j),S.φ.apply_symm_apply]

theorem acts (f : V → ℝ) (hf : D.Flat f) : D.Flat (f ∘ S.ψ) := by
  intro x hx
  simpa only [Function.comp_apply,S.rev,S.atV] using hf _ ((S.live x).mpr hx)

theorem label (v : V) : S.ψ '' D.label v = D.label (S.ψ v) := by
  ext w
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact fun f hf => hy _ (S.acts f hf)
  · intro h
    refine ⟨S.ψ.symm w,?_,S.ψ.apply_symm_apply _⟩
    intro f hf
    have e : f (S.ψ.symm (S.ψ v)) = f (S.ψ.symm w) := h _ (S.inv.acts f hf)
    rwa [S.ψ.symm_apply_apply] at e

def mapped (u : D.Part) : D.Part :=
  ⟨S.ψ '' u.val, by
    obtain ⟨x,hx,h⟩ := u.property
    exact ⟨S.φ x,(S.live x).mpr hx,by rw [← h,S.label,S.atV]⟩⟩

def perm : Equiv.Perm D.Part where
  toFun := S.mapped
  invFun := S.inv.mapped
  left_inv u := by
    apply Subtype.ext
    change S.ψ.symm '' (S.ψ '' u.val) = u.val
    rw [Set.image_image]
    simp
  right_inv u := by
    apply Subtype.ext
    change S.ψ '' (S.ψ.symm '' u.val) = u.val
    rw [Set.image_image]
    simp

variable (u : D.Part)

def positions : D.Positions u ≃ D.Positions (S.perm u) where
  toFun j := ⟨S.φ j, (S.live j).mpr j.property.1, by
    rw [S.atV,← S.label,j.property.2]
    rfl⟩
  invFun j := ⟨S.φ.symm j, (S.inv.live j).mpr j.property.1, by
    have h := S.inv.atV j
    change D.label (D.atV (S.inv.φ j)) = u.val
    rw [h,← S.inv.label,j.property.2]
    exact congrArg Subtype.val (S.perm.symm_apply_apply u)⟩
  left_inv _ := Subtype.ext (S.φ.symm_apply_apply _)
  right_inv _ := Subtype.ext (S.φ.apply_symm_apply _)

def vertices (v : Vertex u) : Vertex (S.perm u) :=
  ⟨S.ψ v,by rw [← S.label,v.property.1];rfl, by
    obtain ⟨j,hj,h⟩ := v.property.2
    exact ⟨S.φ j,(S.live j).mpr hj,by rw [S.atV,h]⟩⟩

theorem vertices_at (j : D.Positions u) :
    vertex (S.perm u) (S.positions u j) = S.vertices u (vertex u j) :=
  Subtype.ext (S.atV _)

theorem image (j : F) : (D.hex j).map S.φ.toEmbedding = D.hex (S.φ j) := by
  simp [hex,S.tip,S.rev]

def triangles : Tri u ≃ Tri (S.perm u) where
  toFun a := ⟨a.val.map S.φ.toEmbedding, by
    obtain ⟨j,h⟩ := a.property
    exact ⟨S.positions u j,by rw [← h,S.image];rfl⟩⟩
  invFun a := ⟨a.val.map S.φ.symm.toEmbedding, by
    obtain ⟨j,h⟩ := a.property
    refine ⟨(S.positions u).symm j,?_⟩
    rw [← h]
    exact (S.inv.image j).symm⟩
  left_inv a := by
    apply Subtype.ext
    change (a.val.map S.φ.toEmbedding).map S.φ.symm.toEmbedding = a.val
    ext x
    simp
  right_inv a := by
    apply Subtype.ext
    change (a.val.map S.φ.symm.toEmbedding).map S.φ.toEmbedding = a.val
    ext x
    simp

theorem triangles_at (j : D.Positions u) :
    tri (S.perm u) (S.positions u j) = S.triangles u (tri u j) :=
  Subtype.ext (S.image _).symm

end Auto
end LinearTest.Repair.Deck
