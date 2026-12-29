import LinearTest.DrawMix

/-! # Disjoint native and external names
The multiplication table uses a named external identity as well.
A zero arithmetic offset can still read the unmodified internal word. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test Words Atom
open scoped BigOperators Classical

abbrev Label (I : Type) (m : ℕ) := I ⊕ GroupAt m

variable {I X : Type} {m t : ℕ}

def parse : Label I m → Option (GroupAt m) := Sum.elim (fun _ => none) some

theorem parse_external (h : GroupAt m) : parse (I := I) (.inr h) = some h := rfl

theorem parse_unique (j : Label I m) (h : GroupAt m) :
    parse j = some h ↔ Sum.inr h = j := by
  cases j <;> simp [parse,eq_comm]

theorem read_external (R : Label I m → Equiv.Perm X) (T : GroupAt m → Equiv.Perm X)
    (h : GroupAt m) : assignPerm parse R T (.inr h) = T h := rfl

theorem read_native (R : Label I m → Equiv.Perm X) (T : GroupAt m → Equiv.Perm X)
    (x : I) : assignPerm parse R T (.inl x) = R (.inl x) := rfl

def offsetWord (a : Residue m) : W (Label I m) :=
  if a = 0 then [] else [(.inr (offset a),true)]

theorem offsetWord_read (R : Label I m → Equiv.Perm X) (T : GroupAt m → Equiv.Perm X)
    (a : Residue m) :
    word (orient (assignPerm parse R T)) (offsetWord a) =
      if a = 0 then 1 else T (generator m ^ a.val) := by
  rw [generator_zmod]
  unfold offsetWord
  split <;> simp [word,orient,read_external]

def anchored (name : Gamma → I) (v : Bits t → Test (Label I m)) :=
  adjoin Sum.inr (fun a => .inl (name a)) v

def externalTests (name : Gamma → I) (m : ℕ) :=
  block (I := Label I m) Sum.inr (fun a => .inl (name a)) choose (generator m)

theorem external_used (name : Gamma → I) (u : W (Label I m) → Bool) (j : I)
    (h : used u (externalTests name m) (.inl j)) :
    ∃ a ∈ Set.range choose, name a = j := by
  let ok (t : Test (Label I m)) := ∀ w ∈ reads u t, ∀ b : Bool, (Sum.inl j,b) ∈ w →
    ∃ a ∈ Set.range choose, name a = j
  have raw (w : W (Label I m))
      (hw : ∀ b : Bool, (Sum.inl j,b) ∈ w → ∃ a ∈ Set.range choose, name a = j) :
      ok (.raw w) := by
    intro v hv
    rw [reads] at hv
    split at hv
    · obtain rfl := List.mem_singleton.mp hv
      exact hw
    · simp at hv
  have hr (a : GroupAt m) (z : Bits (9*m)) : ok (right Sum.inr a z) := by
    unfold right
    cases draw z <;> apply raw <;> simp [mulWord]
  have ho : ∀ z, ok (externalTests name m z) := by
    refine mix_all (mix_all (join_all ?_) (join_all (fun _ => hr _)))
      (mix_all (join_all (fun _ => hr _)) ?_)
    · intro x y
      unfold both
      cases draw x with
      | none => exact raw [] (by simp)
      | some h => exact hr h y
    · intro z
      unfold anchor
      apply raw
      intro b hb
      simp [anchorWord] at hb
      exact ⟨choose z,Set.mem_range_self z,hb.1.symm⟩
  obtain ⟨z,w,hw,b,hb⟩ := h
  exact ho z w hw b hb

theorem anchored_used (name : Gamma → I) (u : W (Label I m) → Bool)
    (v : Bits t → Test (Label I m)) (j : I)
    (h : used u (anchored name v) (.inl j)) :
    (∃ a ∈ Set.range choose, name a = j) ∨ used u v (.inl j) :=
  ((mix_used (externalTests name m) v u (.inl j)).mp h).imp_left (external_used name u j)

end LinearTest.Draw
