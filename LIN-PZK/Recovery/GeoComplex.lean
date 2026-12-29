import Recovery.GeoRaw

/-! # Retained flags, local charts and inclusions of stars and panels -/
noncomputable section
namespace LinearTest.Repair.Source.Assembly
open Finset Star Flags Pruning
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] {A : Source p} {L : Type}
    [Group L] [MulAction L A.F] [MulAction L A.V] [MulAction L A.E]
    (G : A.Assembly m) (h : A.Transports L) (B : Set A.V) {R : Set A.E} (hs : A.H.Symm R)
local notation "𝒟" => G.deck h B hs
variable (u : (G.deck h B hs).Part)

def flags : Flags ((𝒟).Positions u) (Deck.Vertex u) A.E (Deck.Tri u) where
  base := Deck.vertex u
  edge j := A.H.edge j.val
  tri := Deck.tri u
  swap := Deck.r u
  flip := Deck.t u
  side j := A.sign j.val
  swap_sq j := Subtype.ext (A.H.swap_sq j.val)
  flip_sq j := Subtype.ext (A.H.flip_sq j.val)
  base_flip j := Subtype.ext (A.H.base_flip j.val)
  head_third j := Subtype.ext ((𝒟).third j.val j.property.1)
  tri_flip := Deck.tri_flip u
  tri_swap := Deck.tri_swap u
  edge_swap := fun e => h.action.reverse e
  edge_base := fun e => Subtype.ext (A.H.edge_base e)
  side_edge := fun e => G.labels.side _ _ e
  side_flip j := A.sign_flip j.val
  side_sq j := A.sign_sq j.val
  distinct j e := (𝒟).distinct j.val (congrArg Subtype.val e)
  covered := Deck.covered u

local notation "𝒢" => G.flags h B hs u

theorem at_base {v : Deck.Vertex u} {j : (𝒟).Positions u}
    (hj : j ∈ (𝒢).star v) : A.H.base j.val = v.val :=
  congrArg Subtype.val ((𝒢).mem_star.mp hj)

def site (v : Deck.Vertex u) : (𝒢).Site v p (A.U v.val) where
  θ j := A.loc v.val j.val
  flip _ hj := A.loc_flip _ (G.at_base h B hs u hj)
  unique i hi j hj e := by
    have hx := G.at_base h B hs u hi
    have hy := G.at_base h B hs u hj
    have he : (𝒟).hex j.val = (𝒟).hex i.val := congrArg Subtype.val e.symm
    rcases (𝒟).vertex_pair he (hy.trans hx.symm) with he' | he'
    · exact congrArg (A.loc v.val) he'.symm
    · exact (congrArg (A.loc v.val) he').trans (A.loc_flip _ hx) |>.symm
  inj _ hi _ hj hl he := Subtype.ext (A.loc_injective
    (G.at_base h B hs u hi) (G.at_base h B hs u hj) hl he)
  rows _ hi _ hj := G.labels.row_iff (G.at_base h B hs u hi) (G.at_base h B hs u hj)
  lines _ hi _ hj := G.labels.line_iff (G.at_base h B hs u hi) (G.at_base h B hs u hj)

def inclusion : (𝒢).Inclusion A.H B R where
  flag := ⟨Subtype.val,Subtype.val_injective⟩
  vert := Subtype.val
  live v := by
    obtain ⟨x,hx,hv⟩ := v.property.2
    intro hv'
    exact hx (.inr (.inl (.inr (.inl ((congrArg (fun z => z ∈ B) hv).mpr hv')))))
  panel i hm := i.property.1 (.inr (.inl hm))
  stars v := by
    ext j
    rw [mem_image,mem_filter,A.H.mem_star]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨G.at_base h B hs u hk,k.property.1⟩
    · rintro ⟨hj,hl⟩
      let k : (𝒟).Positions u := ⟨j,hl,(congrArg (𝒟).label hj).trans v.property.1⟩
      exact ⟨k,(𝒢).mem_star.mpr (Subtype.ext hj),rfl⟩
  cells i := by
    ext j
    rw [mem_image,mem_filter,A.H.mem_cell]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨(mem_filter.mp hk).2,k.property.1⟩
    · rintro ⟨hj,hl⟩
      let k : (𝒟).Positions u :=
        ⟨j,hl,(congrArg (𝒟).label (A.H.edge_base hj)).trans i.property.2⟩
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

theorem sizes : (G.inclusion h B hs u).Sizes p (fun v => A.U v.val) :=
  ⟨fun v => A.star_size v.val,fun j => G.labels.cell_size j.val⟩

end LinearTest.Repair.Source.Assembly
