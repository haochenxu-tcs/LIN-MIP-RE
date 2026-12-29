import Recovery.MassSource
import Recovery.GeoPanels

/-! # Recovering matched physical panels from three labelled pair spaces

The label of an actual panel is the unordered pair of its two directed
edge labels. Parallel edges remain distinct. Its translation space is
read from either label using the matching law for the panel types. -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Star Repair Finset
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X]
    (P : Atlas p L X)

def pair (f : F X) : Finset (E X) := {P.edge f,P.edge (P.swap f)}

abbrev Physical := {s : Finset (E X) // ∃ f, P.pair f = s}

section
variable [Nonempty X]

def panel (e : E X) : P.Physical :=
  if h : ∃ f, P.edge f = e then ⟨P.pair h.choose,h.choose,rfl⟩
  else ⟨P.pair (Classical.arbitrary (F X)),_,rfl⟩

theorem panel_at (f : F X) : (P.panel (P.edge f)).val = P.pair f := by
  have h : ∃ g, P.edge g = P.edge f := ⟨f,rfl⟩
  rw [panel,dif_pos h]
  change P.pair h.choose = _
  unfold pair
  rw [h.choose_spec,P.reverse h.choose_spec]

theorem same_panel (f g : F X) :
    P.panel (P.edge g) = P.panel (P.edge f) ↔
      P.edge g = P.edge f ∨ P.edge g = P.edge (P.swap f) := by
  rw [Subtype.ext_iff,P.panel_at,P.panel_at]
  constructor
  · intro h
    have he : P.edge g ∈ P.pair f := by rw [← h];simp [pair]
    simpa only [pair,mem_insert,mem_singleton] using he
  · rintro (he | he)
    · unfold pair
      rw [he,P.reverse he]
    · have hh : P.swap (P.swap f) = f := P.swap_inv f
      unfold pair
      rw [he,P.reverse he,hh,pair_comm]

def color (k : P.Physical) : Fin 3 := P.kind k.property.choose.2

theorem color_at {k : P.Physical} {f : F X} (hk : P.panel (P.edge f) = k) :
    P.color k = P.kind f.2 := by
  have he : P.pair k.property.choose = P.pair f :=
    k.property.choose_spec.trans ((congrArg Subtype.val hk.symm).trans (P.panel_at f))
  have hm : P.edge k.property.choose ∈ P.pair f := by rw [← he];simp [pair]
  simp only [pair,mem_insert,mem_singleton] at hm
  rcases hm with hm | hm
  · exact congrArg P.kind (congrArg Prod.fst hm)
  · exact (congrArg P.kind (congrArg Prod.fst hm)).trans (P.same f.2).symm

end

def shift (c : Fin 3) (d : P.D c) (f : F X) : F X :=
  if h : c = P.kind f.2 then (P.move f.2 (cast (congrArg P.D h) d) f.1,f.2) else f

theorem shift_self (t : Tag) (x : X) (d : P.D (P.kind t)) :
    P.shift (P.kind t) d (x,t) = (P.move t d x,t) := by simp [shift]

theorem shift_orbit (c : Fin 3) (f : F X) (hc : c = P.kind f.2) (g : F X) :
    P.edge g = P.edge f ↔ ∃ d, P.shift c d f = g := by
  subst c
  obtain ⟨x,t⟩ := f
  obtain ⟨y,s⟩ := g
  constructor
  · intro he
    have hs : s = t := congrArg Prod.fst he
    subst s
    obtain ⟨d,hd⟩ := (P.orbit t x y).mp he
    exact ⟨d,(P.shift_self t x d).trans (congrArg (fun z => (z,t)) hd)⟩
  · rintro ⟨d,e⟩
    rw [← e,P.shift_self]
    exact (P.orbit t x _).mpr ⟨d,rfl⟩

theorem cross_shift (c : Fin 3) (f : F X) (hc : c = P.kind f.2) (d : P.D c) :
    P.swap (P.shift c d f) = P.shift c d (P.swap f) := by
  subst c
  obtain ⟨x,t⟩ := f
  change P.swap (P.shift (P.kind t) d (x,t)) =
    P.shift (P.kind t) d (P.glue t x,P.rev t)
  rw [P.shift_self,shift,dif_pos (P.same t)]
  exact Prod.ext (P.match_move t d x) rfl

theorem shift_rows (c : Fin 3) (i : Fin 3) (v : (P.j i).V) (w : W (P.j i).U p)
    (hc : c = P.kind (i,true)) :
    ∃ e : P.D c ≃ₗ[ZMod p] (P.j i).U, ∀ d,
      P.shift c d ((P.j i).chart (v,w),i,true) = ((P.j i).chart (v,row (e d) w),i,true) := by
  subst c
  exact ⟨P.rowMap i,fun d => (P.shift_self _ _ d).trans
    (congrArg (fun x => (x,i,true)) (P.rows i d v w))⟩

theorem shift_lines (c : Fin 3) (i : Fin 3) (v : (P.j i).V) (w : W (P.j i).U p)
    (hc : c = P.kind (i,false)) :
    ∃ e : P.D c ≃ₗ[ZMod p] ZMod p, ∀ d,
      P.shift c d ((P.j i).chart (v,w),i,false) = ((P.j i).chart (v,line (e d) w),i,false) := by
  subst c
  exact ⟨P.lineMap i,fun d => (P.shift_self _ _ d).trans
    (congrArg (fun x => (x,i,false)) (P.lines i d v w))⟩

variable [Fintype X] [Nonempty X]

def physical (hd : ∀ i, p ≤ Fintype.card (P.j i).U ∧ Fintype.card (P.j i).U ≤ p^m) :
    P.source.Panels m where
  dim v := hd v.1
  K := P.Physical
  panel := P.panel
  onto k := ⟨k.property.choose,Subtype.ext
    ((P.panel_at _).trans k.property.choose_spec)⟩
  physical := P.same_panel
  D k := P.D (P.color k)
  step k := P.shift (P.color k)
  orbit k i hi := P.shift_orbit (P.color k) i (P.color_at hi)
  cross k i hi := P.cross_shift (P.color k) i (P.color_at hi)
  rows k v w hi := P.shift_rows (P.color k) v.1 v.2 w (P.color_at hi)
  lines k v w hi := P.shift_lines (P.color k) v.1 v.2 w (P.color_at hi)

end LinearTest.PanelRepair.Atlas
