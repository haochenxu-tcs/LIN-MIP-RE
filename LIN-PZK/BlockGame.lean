import SlotSize
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Section 10.1 as a transformation on the reference game's type

Only the positive-probability source rows are used. We enumerate each
global name once, keep the singleton global, and put its variable last
in each block row. Every output row and every output variable occurs.
-/

noncomputable section
namespace PZK.Blocks
open LinearTest.Game PZK.Labels PZK.Sampling
open scoped Classical
variable (G : LCS)

def rowCode : Row G ≃ Fin (Fintype.card (Row G)) := Fintype.equivFin _
def varCode : Public G ≃ Fin (Fintype.card (Public G)) := Fintype.equivFin _

def decode (u : Fin (Fintype.card (Public G))) : Name G := ((varCode G).symm u).val

theorem decode_inj : Function.Injective (decode G) :=
  Subtype.val_injective.comp (varCode G).symm.injective

def named (t : Items G) := varCode G ⟨item G t, t, rfl⟩

@[simp] theorem decode_named (t : Items G) : decode G (named G t) = item G t := by
  simp [decode,named]

def pin := named G none
def share (r : Support G) (i : Ix G r) := named G (some ⟨r,.inl i⟩)
def cycle (r : Support G) (i : Ix G r) := named G (some ⟨r,.inr (.inl i)⟩)
def pair (r : Support G) (p : Pairs G r) := named G (some ⟨r,.inr (.inr p)⟩)

@[simp] theorem decode_pin : decode G (pin G) = .zero := decode_named G none
@[simp] theorem decode_share (r : Support G) (i : Ix G r) :
    decode G (share G r i) = singleName G r i := decode_named G (some ⟨r,.inl i⟩)
@[simp] theorem decode_cycle (r : Support G) (i : Ix G r) :
    decode G (cycle G r i) = .cycle r i := decode_named G (some ⟨r,.inr (.inl i)⟩)
@[simp] theorem decode_pair (r : Support G) (p : Pairs G r) :
    decode G (pair G r p) = pairName G r p := decode_named G (some ⟨r,.inr (.inr p)⟩)

def ports (r : Support G) : Slot G r → Fin 4 → Fin (Fintype.card (Public G))
  | .inl i => ![cycle G r i, share G r i, cycle G r (nextIndex (data G) r i), pin G]
  | .inr p => ![share G r p.val.1, share G r p.val.2, pair G r p, pin G]

theorem triple (r : Support G) (s : Slot G r) :
    Triple (data G) (decode G (ports G r s 0)) (decode G (ports G r s 1))
      (decode G (ports G r s 2)) := by
  cases s with
  | inl i =>
    change Triple _ (decode G (cycle G r i)) (decode G (share G r i))
      (decode G (cycle G r (nextIndex (data G) r i)))
    rw [decode_cycle, decode_share, decode_cycle]
    exact Triple.cycle r i
  | inr p =>
    change Triple _ (decode G (share G r p.val.1)) (decode G (share G r p.val.2))
      (decode G (pair G r p))
    rw [decode_share, decode_share, decode_pair]
    exact Triple.pair r _ _ p.property

theorem last_pin (r : Support G) (s : Slot G r) : ports G r s 3 = pin G := by
  cases s <;> rfl

theorem ports_inj (r : Support G) (s : Slot G r) : Function.Injective (ports G r s) := by
  obtain ⟨az,bz,cz,ab,ac,bc⟩ := (triple G r s).distinct
  have hz : decode G (ports G r s 3) = .zero := by rw [last_pin,decode_pin]
  intro i j he
  have h := congrArg (decode G) he
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (ab h)
    | exact False.elim (ac h)
    | exact False.elim (bc h)
    | exact False.elim (az (h.trans hz))
    | exact False.elim (bz (h.trans hz))
    | exact False.elim (cz (h.trans hz))
    | exact False.elim (ab h.symm)
    | exact False.elim (ac h.symm)
    | exact False.elim (bc h.symm)
    | exact False.elim (az (h.symm.trans hz))
    | exact False.elim (bz (h.symm.trans hz))
    | exact False.elim (cz (h.symm.trans hz))

def width : Row G → ℕ
  | none => 1
  | some _ => 4

def port : (q : Row G) → Fin (width G q) → Fin (Fintype.card (Public G))
  | none => fun _ => pin G
  | some ⟨r,s⟩ => ports G r s

def rhs : Row G → Bool
  | none => false
  | some ⟨r,.inl i⟩ => if i.val+1 = 5*(data G).k r then G.rhs r.val else false
  | some ⟨_,.inr _⟩ => false

theorem port_inj (q : Row G) : Function.Injective (port G q) := by
  rcases q with _ | ⟨r,s⟩
  · exact fun i j _ => Subsingleton.elim (α := Fin 1) i j
  · exact ports_inj G r s

variable (h : ArityFour G)

/-- The 8 extra row bits choose a block slot, including singleton padding. -/
def game : LCS where
  tape := G.tape+8
  rows := Fintype.card (Row G)
  vars := Fintype.card (Public G)
  draw b := rowCode G (draw G h b)
  arity r := width G ((rowCode G).symm r)
  positive r := by cases (rowCode G).symm r <;> simp [width]
  maxArity := 4
  width r := by cases (rowCode G).symm r <;> simp [width]
  port r := port G ((rowCode G).symm r)
  distinct r := port_inj G _
  rhs r := rhs G ((rowCode G).symm r)

theorem game_surj : Function.Surjective (game G h).draw :=
  (rowCode G).surjective.comp (draw_surj G h)

/-- Transport properties of a whole signed row across the final numbering. -/
theorem transfer (P : (n : ℕ) → (Fin n → Fin (Fintype.card (Public G))) → Bool → Prop)
    (q : Row G) :
    P _ ((game G h).port (rowCode G q)) ((game G h).rhs (rowCode G q)) ↔
    P _ (port G q) (rhs G q) := by
  change P _ (port G ((rowCode G).symm (rowCode G q)))
    (rhs G ((rowCode G).symm (rowCode G q))) ↔ _
  rw [Equiv.symm_apply_apply]

theorem game_arity (q : Fin (game G h).rows) :
    (game G h).arity q = 1 ∨ (game G h).arity q = 4 := by
  change width G ((rowCode G).symm q) = 1 ∨ width G ((rowCode G).symm q) = 4
  cases (rowCode G).symm q <;> simp [width]

theorem pin_exists : ∃ r, (game G h).arity r = 1 := by
  refine ⟨rowCode G none, ?_⟩
  change width G ((rowCode G).symm (rowCode G none)) = 1
  rw [Equiv.symm_apply_apply]
  rfl

theorem game_rows : (game G h).rows ≤ 210 * Fintype.card (Support G) + 1 := row_card G h

theorem game_vars : (game G h).vars ≤ 230 * Fintype.card (Support G) + 1 := public_card G h

theorem game_tape : (game G h).tape = G.tape + 8 := rfl

theorem port_named (u : Fin (Fintype.card (Public G))) :
    ∃ q i, port G q i = u := by
  obtain ⟨⟨_,t,rfl⟩,rfl⟩ := (varCode G).surjective u
  rcases t with _ | ⟨r,i | i | p⟩
  · exact ⟨none, (0 : Fin 1), rfl⟩
  · exact ⟨some ⟨r,.inl i⟩, (1 : Fin 4), rfl⟩
  · exact ⟨some ⟨r,.inl i⟩, (0 : Fin 4), rfl⟩
  · exact ⟨some ⟨r,.inr p⟩, (2 : Fin 4), rfl⟩

theorem game_covered (u : Fin (game G h).vars) : ∃ q i, (game G h).port q i = u := by
  obtain ⟨q,i,rfl⟩ := port_named G u
  exact ⟨rowCode G q, (transfer G h (fun _ p _ => ∃ j, p j = port G q i) q).mpr ⟨i,rfl⟩⟩

end PZK.Blocks
