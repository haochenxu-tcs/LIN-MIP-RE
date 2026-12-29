import Recovery.GeoFrames
import LinearTest.RepairConclusion

/-! # Decomposing every stable survivor set, equivariantly

No nonemptiness of the survivor set is used. Each index which exists
has at least one flag by definition, and the indexing type is empty
when all triangles were erased. -/
noncomputable section
namespace LinearTest.Repair.Deck
variable {F V : Type} (D : Deck F V)

def embed : (Σ u, D.Positions u) ↪ F where
  toFun j := j.2.val
  inj' := by
    rintro ⟨u,i⟩ ⟨v,j⟩ e
    have he : i.val = j.val := e
    have hu : u = v := Subtype.ext (i.property.2.symm.trans
      ((congrArg (fun x => D.label (D.atV x)) he).trans j.property.2))
    subst v
    exact congrArg (Sigma.mk u) (Subtype.ext he)

theorem same_part (u v : D.Part) (x : Vertex u) (y : Vertex v)
    (e : x.val = y.val) : u = v :=
  Subtype.ext (x.property.1.symm.trans ((congrArg D.label e).trans y.property.1))

theorem range_embed (j : F) : j ∈ Set.range D.embed ↔ D.live j := by
  constructor
  · rintro ⟨⟨u,k⟩,rfl⟩
    exact k.property.1
  · intro hj
    exact ⟨⟨D.partOf j hj,⟨j,hj,rfl⟩⟩,rfl⟩

end LinearTest.Repair.Deck
end

noncomputable section
namespace LinearTest.Repair.Source.Assembly
open Finset Star Flags Pruning
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] {A : Source p} {L : Type}
    [Group L] [MulAction L A.F] [MulAction L A.V] [MulAction L A.E]
    (G : A.Assembly m) (h : A.Transports L) (B : Set A.V) {R : Set A.E} (hs : A.H.Symm R)
local notation "𝒟" => G.deck h B hs
variable (u : (G.deck h B hs).Part)
variable [Fintype A.E] {δ η : ℝ} (ht : A.H.Stable δ η B R)

/-- The retained component of a given index, with the charts, frames and
star and panel embeddings just constructed. -/
def component (i : (𝒟).Part) : Component p (p^m * (p * p^m)) δ η where
  F := (𝒟).Positions i
  V := Deck.Vertex i
  E := A.E
  T := Deck.Tri i
  F₀ := A.F
  V₀ := A.V
  E₀ := A.E
  nonemp := Deck.inhabited i
  U v := A.U v.val
  G := G.flags h B hs i
  H := A.H
  B := B
  R := R
  A := G.inclusion h B hs i
  S := G.site h B hs i
  D := G.frames h B hs i
  stable := ht
  sizes := G.sizes h B hs i
  reverse := G.frame_reverse h B hs i
  fits := G.fits h B hs i
  full := ⟨Deck.tri_surj i,Deck.triple i⟩
  six t := by
    rw [← Deck.six i t]
    apply congrArg Finset.card
    exact @Finset.filter_congr_decidable _ _ _ _ _
  connected := Deck.connected i
  bound v := G.labels.bound v.val

def selection : Selection A (G.component h B hs ht) where
  flag := (𝒟).embed
  vert _ := Subtype.val
  linear _ _ := LinearEquiv.refl _ _
  crosses _ _ := rfl
  coord i v j hj := ⟨A.plus j.val,(A.loc_index v.val (G.at_base h B hs i hj)).symm⟩

theorem complete : (G.selection h B hs ht).Complete B R where
  injective := (𝒟).same_part
  covers := (𝒟).range_embed

def cover : Cover A (p^m * (p * p^m)) δ η where
  I := (𝒟).Part
  C := G.component h B hs ht
  S := G.selection h B hs ht

variable (hl : Corners.Inv L {i | ¬ A.H.lost B R i})

def symmetry (a : L) : Symmetry (G.component h B hs ht) where
  σ := (G.auto h B hs hl a).perm
  π := (G.auto h B hs hl a).triangles
  φ := (G.auto h B hs hl a).positions
  ρ := (G.auto h B hs hl a).vertices
  base := (G.auto h B hs hl a).vertices_at
  tri := (G.auto h B hs hl a).triangles_at
  chart i v := by
    obtain ⟨τ,α,β,hr,hl',hj⟩ := h.chart a v.val
    exact ⟨τ,α,β,hr,hl',fun j h' => hj j.val (G.at_base h B hs i h')⟩

include hl in
theorem compatible : (G.cover h B hs ht).Compatible L :=
  fun a => ⟨G.symmetry h B hs ht hl a,fun _ _ => rfl⟩

include G h in
theorem decomposes : Decomposes A L (p^m * (p * p^m)) δ η := by
  intro B R _ _ hs hl ht
  exact ⟨G.cover h B hs ht,G.complete h B hs ht,G.compatible h B hs ht hl⟩

end LinearTest.Repair.Source.Assembly
