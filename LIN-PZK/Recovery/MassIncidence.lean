import Recovery.MassAtlas

/-! # The unpruned corner incidence system from three gluings -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Star Pruning
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X] (P : Atlas p L X)

theorem move_zero (t : Tag) (x : X) : P.move t 0 x = x := by
  obtain ⟨i,b⟩ := t
  obtain ⟨⟨v,w⟩,rfl⟩ := (P.j i).chart.surjective x
  cases b <;> simp [P.rows,P.lines,row,line]

theorem move_add (t : Tag) (a b : P.D (P.kind t)) (x : X) :
    P.move t a (P.move t b x) = P.move t (a+b) x := by
  obtain ⟨i,c⟩ := t
  obtain ⟨⟨v,w⟩,rfl⟩ := (P.j i).chart.surjective x
  cases c <;> simp [P.rows,P.lines,row,line,add_smul,add_assoc,add_comm,add_left_comm]

theorem move_at (t : Tag) (d : P.D (P.kind t)) (x : X) :
    P.base (P.move t d x,t) = P.base (x,t) := by
  obtain ⟨i,b⟩ := t
  obtain ⟨⟨v,w⟩,rfl⟩ := (P.j i).chart.surjective x
  cases b <;> simp [base,P.rows,P.lines]

theorem move_equiv (a : L) (t : Tag) (d : P.D (P.kind t)) (x : X) :
    P.move t d (a • x) = a • P.move t d x := by
  obtain ⟨i,b⟩ := t
  obtain ⟨⟨v,w⟩,rfl⟩ := (P.j i).chart.surjective x
  cases b <;> simp only [← (P.j i).equivariant,P.rows,P.lines]

theorem orbit (t : Tag) (x y : X) :
    P.edge (y,t) = P.edge (x,t) ↔ ∃ d, P.move t d x = y := by
  constructor
  · intro h
    have hh : y ∈ (P.edge (y,t)).2 := ⟨0,P.move_zero t y⟩
    rw [h] at hh
    exact hh
  · rintro ⟨d,rfl⟩
    refine Prod.ext rfl ?_
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a+d,(P.move_add t a d x).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a-d,(P.move_add t (a-d) d x).trans (by rw [sub_add_cancel])⟩

theorem reverse {f g : F X} (he : P.edge f = P.edge g) :
    P.edge (P.swap f) = P.edge (P.swap g) := by
  obtain ⟨x,s⟩ := f
  obtain ⟨y,t⟩ := g
  obtain rfl : s = t := congrArg Prod.fst he
  obtain ⟨d,rfl⟩ := (P.orbit _ _ _).mp he
  exact (P.orbit (P.rev s) _ _).mpr ⟨_,(P.match_move s d y).symm⟩

theorem base_of_edge {f g : F X} (he : P.edge f = P.edge g) : P.base f = P.base g := by
  obtain ⟨x,s⟩ := f
  obtain ⟨y,t⟩ := g
  obtain rfl : s = t := congrArg Prod.fst he
  obtain ⟨d,rfl⟩ := (P.orbit _ _ _).mp he
  exact P.move_at _ _ _

theorem at_chart (i : Fin 3) (v : (P.j i).V) (w : W (P.j i).U p) (b : Bool) :
    P.base ((P.j i).chart (v,w),i,b) = ⟨i,v⟩ := by simp [base]

def geometry : Corners (F X) P.V (E X) where
  base := P.base
  edge := P.edge
  swap := P.swap
  flip := flip X
  erased := P.erased
  swap_sq := P.swap_inv
  flip_sq := flip_inv
  base_flip _ := rfl
  edge_base := P.base_of_edge
  edge_head h := P.base_of_edge (P.reverse h)
  third i h := (congrArg P.base (not_ne_iff.mp h)).symm
  covered := by
    rintro ⟨i,v⟩
    exact ⟨_,P.at_chart i v 0 true⟩

end LinearTest.PanelRepair.Atlas
