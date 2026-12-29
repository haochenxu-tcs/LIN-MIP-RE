import BlockNames
import Mathlib.Data.Nat.Pairing

/-!
# Explicit tagged names for enumerating the transformation

Rows retain their original positive row identifier. Pair variables have
a sorted, global identifier independent of the row and orientation. These
are intermediate names, before compact numbering of distinct questions.
-/
namespace PZK.Names
open LinearTest.Game PZK.Labels
variable {n : ℕ}

def row (G : LCS) : Blocks.Row G → ℕ
  | none => Nat.pair 0 0
  | some ⟨r,.inl i⟩ => Nat.pair 1 (Nat.pair r.val.val i.val)
  | some ⟨r,.inr p⟩ => Nat.pair 2 (Nat.pair r.val.val (Nat.pair p.val.1.val p.val.2.val))

theorem row_inj (G : LCS) : Function.Injective (row G) := by
  rintro (_ | ⟨r,i | p⟩) (_ | ⟨s,j | q⟩) h <;> simp [row] at h
  · rfl
  · have hr : r = s := Subtype.ext (Fin.ext h.1)
    subst s
    have hi : i = j := Fin.ext h.2
    rw [hi]
  · have hr : r = s := Subtype.ext (Fin.ext h.1)
    subst s
    have hp : p = q := Subtype.ext (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
    rw [hp]

def share (s : Share (Fin n)) := Nat.pair s.1.val s.2.val

theorem share_inj : Function.Injective (share (n := n)) := by
  intro s t h
  obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

def unordered (d : Pair (Fin n)) : ℕ :=
  Quotient.lift (fun p : Distinct (Fin n) => Nat.pair (min (share p.fst) (share p.snd))
    (max (share p.fst) (share p.snd))) (by
      intro p q h
      dsimp only
      rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,min_comm,max_comm]) d

private theorem sorted {a b c d : ℕ} (h : min a b = min c d ∧ max a b = max c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by omega

theorem unordered_inj : Function.Injective (unordered (n := n)) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro p q h
  change Nat.pair (min (share p.fst) (share p.snd)) (max (share p.fst) (share p.snd)) =
    Nat.pair (min (share q.fst) (share q.snd)) (max (share q.fst) (share q.snd)) at h
  apply Quotient.sound
  rcases sorted (Nat.pair_eq_pair.mp h) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨share_inj h₁,share_inj h₂⟩
  · exact Or.inr ⟨share_inj h₁,share_inj h₂⟩

def variableCode (G : LCS) : Blocks.Name G → ℕ
  | .zero => Nat.pair 0 0
  | .single s => Nat.pair 1 (share s)
  | .cycle r i => Nat.pair 2 (Nat.pair r.val.val i.val)
  | .pair d => Nat.pair 3 (unordered d)

@[simp] theorem variableCode_pairVar (G : LCS) (s t : Share (Fin G.vars)) (h : s ≠ t) :
    variableCode G (pairVar s t h) =
      Nat.pair 3 (Nat.pair (min (share s) (share t)) (max (share s) (share t))) := rfl

theorem variableCode_inj (G : LCS) : Function.Injective (variableCode G) := by
  rintro (_ | a | p | ⟨r,i⟩) (_ | b | q | ⟨s,j⟩) h <;> simp [variableCode] at h
  · rfl
  · rw [share_inj h]
  · rw [unordered_inj h]
  · have hr : r = s := Subtype.ext (Fin.ext h.1)
    subst s
    have hi : i = j := Fin.ext h.2
    rw [hi]

end PZK.Names
