import Recovery.GeoPanels

/-! # Simultaneous affine coordinates on the two matched endpoint cells

Only one origin is chosen per physical panel. A coordinate is read from
the unordered pair of a flag and its crossing. Hence its value does not
depend on which endpoint is visited first. -/
noncomputable section
namespace LinearTest.Repair.Source.Panels
open Finset Star Flags Pruning
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] {A : Source p} (P : A.Panels m)

def origin (k : P.K) : A.F := (P.onto k).choose

theorem at_origin (k : P.K) : P.panel (A.H.edge (P.origin k)) = k :=
  (P.onto k).choose_spec

def offset (k : P.K) (s : Finset A.F) : P.D k :=
  if h : ∃ d, P.step k d (P.origin k) ∈ s then h.choose else 0

def read (k : P.K) (j : A.F) : P.D k := P.offset k {j,A.H.swap j}

theorem read_swap (k : P.K) (j : A.F) : P.read k (A.H.swap j) = P.read k j := by
  unfold read
  rw [A.H.swap_sq j,pair_comm]

def panelFrame (k : P.K) : Frame p A.F where
  D := P.D k
  coord := P.read k

def oriented (k : P.K) (i : A.F) : A.F :=
  if A.H.edge i = A.H.edge (P.origin k) then P.origin k else A.H.swap (P.origin k)

theorem orientation {k : P.K} {i : A.F} (hi : P.panel (A.H.edge i) = k) :
    A.H.edge (P.oriented k i) = A.H.edge i := by
  have e := (P.physical (P.origin k) i).mp (hi.trans (P.at_origin k).symm)
  unfold oriented
  split
  · exact (by assumption : A.H.edge i = A.H.edge (P.origin k)).symm
  · exact (e.resolve_left (by assumption)).symm

theorem read_spec {k : P.K} {j : A.F} (hj : P.panel (A.H.edge j) = k) :
    P.step k (P.read k j) (P.origin k) = j ∨ P.step k (P.read k j) (P.origin k) = A.H.swap j := by
  have exists_d : ∃ d, P.step k d (P.origin k) ∈ ({j,A.H.swap j} : Finset A.F) := by
    rcases (P.physical (P.origin k) j).mp (hj.trans (P.at_origin k).symm) with e | e
    · obtain ⟨d,hd⟩ := (P.orbit k _ (P.at_origin k) j).mp e
      exact ⟨d,mem_insert.mpr (.inl hd)⟩
    · have e' : A.H.edge (A.H.swap j) = A.H.edge (P.origin k) := by
        simpa only [A.H.swap_sq (P.origin k)] using P.reverse e
      obtain ⟨d,hd⟩ := (P.orbit k _ (P.at_origin k) _).mp e'
      exact ⟨d,mem_insert.mpr (.inr (mem_singleton.mpr hd))⟩
  have h : P.step k (P.read k j) (P.origin k) ∈ ({j,A.H.swap j} : Finset A.F) := by
    unfold read offset
    rw [dif_pos exists_d]
    exact exists_d.choose_spec
  simpa only [mem_insert,mem_singleton] using h

variable (hn : ∀ i, A.H.base i ≠ A.H.base (A.H.swap i))
include hn in
theorem sends {k : P.K} {i j : A.F} (hi : P.panel (A.H.edge i) = k)
    (he : A.H.edge j = A.H.edge i) : P.step k (P.read k j) (P.oriented k i) = j := by
  have jk := (congrArg P.panel he).trans hi
  have hu := (P.orbit k _ (P.at_origin k) _).mpr (show ∃ d,
    P.step k d (P.origin k) = P.step k (P.read k j) (P.origin k) from ⟨_,rfl⟩)
  have hne : A.H.edge j ≠ A.H.edge (A.H.swap j) := fun h => hn _ (A.H.edge_base h)
  unfold oriented
  split
  · rename_i h
    apply (P.read_spec jk).resolve_right
    intro e
    exact hne ((he.trans h).trans (hu.symm.trans (congrArg A.H.edge e)))
  · rename_i h
    rw [← P.cross _ _ (P.at_origin k)]
    have hh := (P.read_spec jk).resolve_left (fun e =>
      h (he.symm.trans ((congrArg A.H.edge e.symm).trans hu)))
    rw [hh,A.H.swap_sq j]

/-- Derive the original affine calibration directly from the two
translation laws. The only extra data here concern erased triangles. -/
def assemble (erase : ∀ i, A.H.erased (A.H.flip i) ↔ A.H.erased i)
    (circuit : ∀ i, ¬ A.H.erased i →
      A.H.flip (A.H.swap (A.H.flip i)) = A.H.swap (A.H.flip (A.H.swap i))) :
    A.Assembly m where
  labels := P.labels
  erase := erase
  circuit := circuit
  frame e := P.panelFrame (P.panel e)
  reverse i := congrArg P.panelFrame (P.swap_panel i)
  match_coord i := P.read_swap _ i
  along_rows v i h hi := by
    let k := P.panel (A.H.edge i)
    let x := P.oriented k i
    have hx : A.H.edge x = A.H.edge i := P.orientation rfl
    have hx' := A.idx_pos ((A.H.edge_base hx).trans h) ((P.labels.side _ _ hx).trans hi)
    obtain ⟨e,he⟩ := P.rows k v (A.loc v x) (by rw [hx',hx])
    refine ⟨e,(A.loc v x).1,fun j hj => ?_⟩
    have hs := he (P.read k j)
    rw [hx',P.sends hn rfl hj] at hs
    have hcoord := congrArg (fun y => (A.loc v y).1) hs
    simpa only [A.loc_at,row,add_comm] using hcoord
  along_lines v i h hi := by
    let k := P.panel (A.H.edge i)
    let x := P.oriented k i
    have hx : A.H.edge x = A.H.edge i := P.orientation rfl
    have hx' := A.idx_neg ((A.H.edge_base hx).trans h)
      (fun h' => hi ((P.labels.side _ _ hx).symm.trans h'))
    obtain ⟨e,he⟩ := P.lines k v (A.loc v x) (by rw [hx',hx])
    refine ⟨e,(A.loc v x).2.1,fun j hj => ?_⟩
    have hs := he (P.read k j)
    rw [hx',P.sends hn rfl hj] at hs
    have hcoord := congrArg (fun y => (A.loc v y).2.1) hs
    simpa only [A.loc_at,line,add_comm] using hcoord

end LinearTest.Repair.Source.Panels
