import Recovery.GeoComplex

/-! # Descent of the matched affine panel coordinates to triangles

A triangle has exactly one flag on each incident directed edge. If the
opposite orientation of that edge is used to read the common coordinate,
the matching law gives the same value. This also covers parallel edges. -/
noncomputable section
namespace LinearTest.Repair.Source.Assembly
open Finset Star Flags Pruning
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] {A : Source p} {L : Type}
    [Group L] [MulAction L A.F] [MulAction L A.V] [MulAction L A.E]
    (G : A.Assembly m) (h : A.Transports L) (B : Set A.V) {R : Set A.E} (hs : A.H.Symm R)
local notation "𝒟" => G.deck h B hs
variable (u : (G.deck h B hs).Part)

local notation "𝒢" => G.flags h B hs u

theorem unique_flag {j k : (𝒟).Positions u}
    (ht : Deck.tri u k = Deck.tri u j) (he : A.H.edge k.val = A.H.edge j.val) :
    k = j := by
  have hb := A.H.edge_base he
  have hh : (𝒟).hex k.val = (𝒟).hex j.val := congrArg Subtype.val ht
  apply Subtype.ext
  apply A.loc_injective hb rfl _ (G.labels.side _ _ he)
  rcases (𝒟).vertex_pair hh hb with hx | hx
  · exact congrArg _ hx
  · exact (congrArg (A.loc _) hx).trans (A.loc_flip _ rfl)

/-- Test for an unoriented panel using one of its directed labels. -/
def touches (e : A.E) (k : (𝒟).Positions u) : Prop :=
  A.H.edge k.val = e ∨ A.H.edge (A.H.swap k.val) = e

theorem touches_reverse (i : A.F) :
    G.touches h B hs u (A.H.edge (A.H.swap i)) = G.touches h B hs u (A.H.edge i) := by
  funext k
  have rev {x y : A.F} : A.H.edge (A.H.swap x) = A.H.edge (A.H.swap y) ↔
      A.H.edge x = A.H.edge y := by
    refine ⟨fun e => ?_,h.action.reverse⟩
    simpa only [A.H.swap_sq x,A.H.swap_sq y] using h.action.reverse e
  have rev' : A.H.edge k.val = A.H.edge (A.H.swap i) ↔ A.H.edge (A.H.swap k.val) = A.H.edge i := by
    simpa only [A.H.swap_sq k.val] using rev (x:=A.H.swap k.val) (y:=i)
  exact propext (by unfold touches; rw [rev,rev',or_comm])

def descend (D : Frame p A.F) (P : (𝒟).Positions u → Prop) : Frame p (Deck.Tri u) where
  D := D.D
  coord t := if z : ∃ k, Deck.tri u k = t ∧ P k then D.coord z.choose.val else 0

def frames (e : A.E) : Frame p (Deck.Tri u) :=
  G.descend h B hs u (G.frame e) (G.touches h B hs u e)

theorem frame_reverse (i : (𝒟).Positions u) :
    G.frames h B hs u ((𝒢).edge ((𝒢).swap i)) = G.frames h B hs u ((𝒢).edge i) := by
  change G.frames h B hs u (A.H.edge (A.H.swap i.val)) = G.frames h B hs u (A.H.edge i.val)
  unfold frames
  rw [G.reverse,G.touches_reverse]

theorem coord (e : A.E) (j : (𝒟).Positions u) (hj : A.H.edge j.val = e) :
    (G.frames h B hs u e).coord (Deck.tri u j) = (G.frame e).coord j.val := by
  subst e
  have hz : ∃ k, Deck.tri u k = Deck.tri u j ∧ G.touches h B hs u (A.H.edge j.val) k :=
    ⟨j,rfl,Or.inl rfl⟩
  simp only [frames,descend,dif_pos hz]
  obtain ⟨ht,he⟩ := hz.choose_spec
  rcases he with he | he
  · exact congrArg (fun k : (𝒟).Positions u => (G.frame (A.H.edge j.val)).coord k.val)
      (G.unique_flag h B hs u ht he)
  · have hx := G.unique_flag h B hs u ((Deck.tri_swap u hz.choose).trans ht) he
    have hy : hz.choose.val = A.H.swap j.val :=
      (A.H.swap_sq _).symm.trans (congrArg (fun k : (𝒟).Positions u => A.H.swap k.val) hx)
    exact (congrArg (G.frame (A.H.edge j.val)).coord hy).trans (G.match_coord j.val)

theorem fits (v : Deck.Vertex u) :
    (G.site h B hs u v).Fits (G.frames h B hs u) := by
  intro i hi
  have hi' := G.at_base h B hs u hi
  constructor
  · intro hp
    obtain ⟨e,b,hb⟩ := G.along_rows v.val i.val hi' hp
    refine ⟨e,b,fun j hj => ?_⟩
    exact (hb j.val hj).trans (congrArg (fun z => e z + b) (G.coord h B hs u _ j hj).symm)
  · intro hn
    obtain ⟨e,b,hb⟩ := G.along_lines v.val i.val hi' hn
    refine ⟨e,b,fun j hj => ?_⟩
    exact (hb j.val hj).trans (congrArg (fun z => e z + b) (G.coord h B hs u _ j hj).symm)

end LinearTest.Repair.Source.Assembly
