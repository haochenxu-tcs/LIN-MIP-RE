import RowData

/-!
# Lemma 10.4. Distinct homogeneous labels for the five-share gadget

We give coordinates for the quotient in (202). For each variable v, the
first four basis vectors have their usual four-bit labels and the fifth
has label 1111. Hence a subset of the five contributes the four membership
bits XOR the fifth membership bit. There is one additional independent
coordinate for each row name. The result holds even for the ambient
variable alphabet containing pairs that are never tested.
-/

namespace PZK.Labels

variable {R V : Type}

abbrev Coord (R V : Type) := R ⊕ (V × Fin 4)

private theorem five_shares :
    ∀ a b c d : Fin 5, ¬∀ e : Fin 5, e = a ∨ e = b ∨ e = c ∨ e = d := by decide

noncomputable section
open scoped Classical

private def bit (p : Prop) : Bool := decide p

@[simp] private theorem bit_true (p : Prop) : bit p = true ↔ p :=
  decide_eq_true_iff

@[simp] private theorem bit_false (p : Prop) : bit p = false ↔ ¬p :=
  decide_eq_false_iff_not

private theorem bit_iff (p q : Prop) : bit p = bit q ↔ (p ↔ q) := by
  rw [Bool.eq_iff_iff, bit_true, bit_true]

private theorem bit_or (p q : Prop) (h : p → ¬q) :
    bit (p ∨ q) = (bit p ^^ bit q) := by
  by_cases a : p <;> by_cases b : q
  · exact False.elim (h a b)
  all_goals simp [bit, a, b]

private theorem regroup (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def encode (f : Share V → Prop) (x : V × Fin 4) : Bool :=
  bit (f (x.1, x.2.castSucc)) ^^ bit (f (x.1, 4))

private theorem encode_xor (f g h : Share V → Prop)
    (he : ∀ s, bit (h s) = (bit (f s) ^^ bit (g s))) (x : V × Fin 4) :
    encode h x = (encode f x ^^ encode g x) := by
  unfold encode
  rw [he, he, regroup]

/-- Equality in the quotient means that for each v the two sets agree
either on every one of its five shares or on none of them. -/
private theorem agree (f g : Share V → Prop)
    (he : ∀ x, encode f x = encode g x) (v : V) (t u : Fin 5) :
    (f (v,t) ↔ g (v,t)) ↔ (f (v,u) ↔ g (v,u)) := by
  have key (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
      (a = c ↔ b = d) := by
    revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide
  have compare4 (i : Fin 5) : (f (v,i) ↔ g (v,i)) ↔ (f (v,4) ↔ g (v,4)) := by
    by_cases hi : i.val < 4
    · rw [← bit_iff (f (v,i)), ← bit_iff (f (v,4))]
      exact key _ _ _ _ (he (v, ⟨i.val, hi⟩))
    · have h4 : i = 4 := by omega
      rw [h4]
  exact (compare4 t).trans (compare4 u).symm

private def inPair (d : Pair V) : Share V → Prop :=
  Quotient.lift (fun p s => s = p.fst ∨ s = p.snd) (by
    intro a b h
    funext s
    dsimp only
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, or_comm]) d

/-- Set of shares strictly before position n in block r. -/
private def before (G : Rows R V) (r : R) (n : Nat) (s : Share V) : Prop :=
  ∃ j : Fin (G.k r), G.entry r j = s.1 ∧ j.val + s.2.val * G.k r < n

private def raw {G : Rows R V} : Var G → Share V → Prop
  | .zero => fun _ => False
  | .single a => fun s => s = a
  | .pair d => inPair d
  | .cycle r i => before G r i.val

private def marker {G : Rows R V} : Var G → Option R
  | .cycle r _ => some r
  | _ => none

def label (G : Rows R V) (u : Var G) : Coord R V → Bool
  | .inl r => bit (marker u = some r)
  | .inr x => encode (raw u) x

@[simp] theorem label_zero (G : Rows R V) : label G .zero = fun _ => false := by
  funext x
  cases x <;> simp [label, marker, encode, raw, bit]

theorem pair_xor (G : Rows R V) (s t : Share V) (h : s ≠ t) (x : Coord R V) :
    label G (pairVar s t h) x = (label G (.single s) x ^^ label G (.single t) x) := by
  cases x with
  | inl r => simp [label, marker, pairVar, bit]
  | inr y =>
    apply encode_xor (raw (G := G) (.single s)) (raw (G := G) (.single t))
      (raw (G := G) (pairVar s t h)) _ y
    intro a
    exact bit_or (a = s) (a = t) (fun ha hb => h (ha.symm.trans hb))

private theorem entry_before (G : Rows R V) (r : R) (n : Nat)
    (j : Fin (G.k r)) (t : Fin 5) :
    before G r n (G.entry r j, t) ↔ j.val + t.val * G.k r < n := by
  constructor
  · rintro ⟨i, h, hi⟩
    have e := G.inj r i j h
    subst i
    exact hi
  · exact fun h => ⟨j, rfl, h⟩

private theorem slot_eq (G : Rows R V) (r : R) (i : Index G r) :
    i.val % G.k r + i.val / G.k r * G.k r = i.val := by
  rw [Nat.mul_comm (i.val / G.k r) (G.k r), Nat.mod_add_div]

private theorem before_succ (G : Rows R V) (r : R) (i : Index G r) (s : Share V) :
    before G r (i.val+1) s ↔ before G r i.val s ∨ s = atIndex G r i := by
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases ht : j.val + s.2.val * G.k r < i.val
    · exact Or.inl ⟨j,hj,ht⟩
    · have hi : i.val = j.val + s.2.val * G.k r := by omega
      right
      apply Prod.ext
      · apply hj.symm.trans
        apply congrArg (G.entry r)
        apply Fin.ext
        change j.val = i.val % G.k r
        rw [hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      · apply Fin.ext
        change s.2.val = i.val / G.k r
        rw [hi, Nat.add_mul_div_right _ _ (G.pos r), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · rintro (⟨j,hj,h⟩ | h)
    · exact ⟨j,hj,Nat.lt_succ_of_lt h⟩
    · subst s
      unfold atIndex
      rw [entry_before]
      exact Nat.lt_succ.mpr (Nat.le_of_eq (slot_eq G r i))

private theorem before_full (G : Rows R V) (r : R) (v : V) (t : Fin 5) :
    before G r (5 * G.k r) (v,t) ↔ ∃ j : Fin (G.k r), G.entry r j = v := by
  constructor
  · rintro ⟨j,hj,_⟩
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨j,hj,?_⟩
    have h := Nat.mul_le_mul_right (G.k r) (show t.val + 1 ≤ 5 from t.isLt)
    rw [Nat.succ_mul] at h
    change j.val + t.val * G.k r < 5 * G.k r
    omega

private theorem before_wrap (G : Rows R V) (r : R) (i : Index G r) (y : V × Fin 4) :
    encode (before G r (nextIndex G r i).val) y =
      encode (before G r (i.val+1)) y := by
  unfold nextIndex
  split
  · rfl
  · have hi : i.val + 1 = 5 * G.k r := by omega
    rw [hi]
    unfold encode
    rw [before_full, before_full, Bool.xor_self]
    have empty (s : Share V) : ¬ before G r 0 s := by
      rintro ⟨j,_,hj⟩
      exact Nat.not_lt_zero _ hj
    rw [(bit_false _).mpr (empty _), (bit_false _).mpr (empty _), Bool.xor_self]

theorem cycle_xor (G : Rows R V) (r : R) (i : Index G r) (x : Coord R V) :
    label G (.cycle r (nextIndex G r i)) x =
      (label G (.cycle r i) x ^^ label G (.single (atIndex G r i)) x) := by
  cases x with
  | inl r' => simp [label, marker, bit]
  | inr y =>
    refine (before_wrap G r i y).trans (encode_xor (before G r i.val)
      (fun s => s = atIndex G r i) _ ?_ y)
    intro s
    rw [before_succ]
    apply bit_or
    intro h hs
    subst s
    unfold atIndex at h
    rw [entry_before] at h
    exact (Nat.ne_of_lt h) (slot_eq G r i)

theorem Triple.xor {G : Rows R V} {a b c : Var G} (h : Triple G a b c) (x : Coord R V) :
    label G c x = (label G a x ^^ label G b x) := by
  cases h with
  | cycle r i => exact cycle_xor G r i x
  | pair _ _ _ _ => exact pair_xor G _ _ _ x

private theorem same_marker (G : Rows R V) {a b : Var G} (h : label G a = label G b) :
    marker a = marker b := by
  have eq (r : R) : marker a = some r ↔ marker b = some r :=
    (bit_iff _ _).mp (congrFun h (.inl r))
  cases ha : marker a with
  | some r => exact ((eq r).mp ha).symm
  | none =>
    cases hb : marker b with
    | none => rfl
    | some r => exact ha.symm.trans ((eq r).mpr hb)

private theorem raw_agree (G : Rows R V) {a b : Var G} (h : label G a = label G b)
    (v : V) (t u : Fin 5) :
    (raw a (v,t) ↔ raw b (v,t)) ↔ (raw a (v,u) ↔ raw b (v,u)) :=
  agree _ _ (fun x => congrFun h (.inr x)) v t u

private theorem small_support {G : Rows R V} (a : Var G) (ha : marker a = none) :
    ∃ p q : Fin 5, ∀ v t, raw a (v,t) → t = p ∨ t = q := by
  cases a with
  | zero => exact ⟨0,0,fun _ _ h => False.elim h⟩
  | single s => exact ⟨s.2,s.2,fun _ _ h => Or.inl (congrArg Prod.snd h)⟩
  | pair d =>
    refine Quotient.inductionOn d ?_
    intro z
    refine ⟨z.fst.2,z.snd.2,?_⟩
    intro v t h
    change (v,t) = z.fst ∨ (v,t) = z.snd at h
    exact h.imp (congrArg Prod.snd) (congrArg Prod.snd)
  | cycle _ _ => cases ha

private theorem equal_support (G : Rows R V) {a b : Var G} (h : label G a = label G b)
    (ha : marker a = none) (hb : marker b = none) (s : Share V) :
    raw a s ↔ raw b s := by
  obtain ⟨p,q,ha'⟩ := small_support a ha
  obtain ⟨w,z,hb'⟩ := small_support b hb
  apply Classical.byContradiction
  intro hn
  apply five_shares p q w z
  intro e
  by_cases h₁ : raw a (s.1,e)
  · rcases ha' _ _ h₁ with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  by_cases h₂ : raw b (s.1,e)
  · exact Or.inr (Or.inr (hb' _ _ h₂))
  exact False.elim (hn ((raw_agree G h s.1 e s.2).mp (iff_of_false h₁ h₂)))

private theorem pair_eq {V : Type} (d e : Pair V)
    (he : ∀ s, inPair d s ↔ inPair e s) : d = e := by
  revert he
  refine Quotient.inductionOn₂ d e ?_
  intro x y h
  have h₁ : x.fst = y.fst ∨ x.fst = y.snd := (h x.fst).mp (Or.inl rfl)
  have h₂ : x.snd = y.fst ∨ x.snd = y.snd := (h x.snd).mp (Or.inr rfl)
  apply Quotient.sound
  rcases h₁ with a | a <;> rcases h₂ with b | b
  · exact False.elim (x.ne (a.trans b.symm))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact False.elim (x.ne (a.trans b.symm))

private theorem single_pair_ne (s : Share V) (d : Pair V) :
    ¬∀ x, x = s ↔ inPair d x := by
  refine Quotient.inductionOn d ?_
  intro z h
  have h₁ : z.fst = s := (h z.fst).mpr (Or.inl rfl)
  have h₂ : z.snd = s := (h z.snd).mpr (Or.inr rfl)
  exact z.ne (h₁.trans h₂.symm)

private theorem pair_nonempty (d : Pair V) : ∃ s, inPair d s :=
  Quotient.inductionOn d (fun z => ⟨z.fst, Or.inl rfl⟩)

private theorem unmarked_eq (G : Rows R V) {a b : Var G} (ha : marker a = none)
    (hb : marker b = none) (he : ∀ s, raw a s ↔ raw b s) : a = b := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | single s => exact False.elim ((he s).mpr rfl)
    | pair d =>
      obtain ⟨s,h⟩ := pair_nonempty d
      exact False.elim ((he s).mpr h)
    | cycle _ _ => cases hb
  | single s =>
    cases b with
    | zero => exact False.elim ((he s).mp rfl)
    | single t => exact congrArg Var.single ((he s).mp rfl)
    | pair d => exact False.elim (single_pair_ne s d he)
    | cycle _ _ => cases hb
  | pair d =>
    cases b with
    | zero =>
      obtain ⟨s,h⟩ := pair_nonempty d
      exact False.elim ((he s).mp h)
    | single s => exact False.elim (single_pair_ne s d (fun x => (he x).symm))
    | pair e => exact congrArg Var.pair (pair_eq d e he)
    | cycle _ _ => cases hb
  | cycle _ _ => cases ha

/-- A nonempty proper interval of the repeated list cannot contain either
zero or five copies of every original variable. The column at the left
endpoint must be full, making the interval start in the first pass and
end in the fifth. The column of the excluded right endpoint must be empty,
but its second occurrence then lies in the interval. -/
private theorem cycle_ne (G : Rows R V) (r : R) {i j : Index G r}
    (hij : i.val < j.val) : label G (.cycle r i) ≠ label G (.cycle r j) := by
  intro h
  have column (a : Fin (G.k r)) (t u : Fin 5) :
      (a.val + t.val * G.k r < i.val ↔ a.val + t.val * G.k r < j.val) ↔
      (a.val + u.val * G.k r < i.val ↔ a.val + u.val * G.k r < j.val) := by
    have eq := raw_agree G h (G.entry r a) t u
    simp only [raw, entry_before] at eq
    exact eq
  let first (b : Index G r) : Fin (G.k r) := ⟨b.val % G.k r, Nat.mod_lt _ (G.pos r)⟩
  let pass (b : Index G r) : Fin 5 :=
    ⟨b.val / G.k r, (Nat.div_lt_iff_lt_mul (G.pos r)).mpr b.isLt⟩
  have pos (b : Index G r) : (first b).val + (pass b).val * G.k r = b.val :=
    slot_eq G r b
  have left := column (first i) (pass i) 0
  have right := column (first i) (pass i) 4
  have middle := column (first j) (pass j) 1
  rw [pos] at left right middle
  change (i.val < i.val ↔ i.val < j.val) ↔
    ((first i).val + 0 * G.k r < i.val ↔ (first i).val + 0 * G.k r < j.val) at left
  change (i.val < i.val ↔ i.val < j.val) ↔
    ((first i).val + 4 * G.k r < i.val ↔ (first i).val + 4 * G.k r < j.val) at right
  change (j.val < i.val ↔ j.val < j.val) ↔
    ((first j).val + 1 * G.k r < i.val ↔ (first j).val + 1 * G.k r < j.val) at middle
  omega

/-- The label map is injective, also when different row names encode the
same equation. No arity bound beyond positivity is required. -/
theorem label_injective (G : Rows R V) {a b : Var G} (h : label G a = label G b) :
    a = b := by
  have hm := same_marker G h
  cases ha : marker a with
  | none =>
    have hb := hm.symm.trans ha
    exact unmarked_eq G ha hb (equal_support G h ha hb)
  | some r =>
    have hb := hm.symm.trans ha
    cases a with
    | cycle u i =>
      have hu : u = r := Option.some.inj ha
      subst u
      cases b with
      | cycle v j =>
        have hv : v = r := Option.some.inj hb
        subst v
        have hn : i.val = j.val := by
          have h₁ : ¬ i.val < j.val := fun lt => cycle_ne G r lt h
          have h₂ : ¬ j.val < i.val := fun lt => cycle_ne G r lt h.symm
          omega
        exact congrArg (Var.cycle r) (Fin.ext hn)
      | _ => cases hb
    | _ => cases ha

theorem label_nonzero (G : Rows R V) {a : Var G} (ha : a ≠ .zero) :
    label G a ≠ (fun _ => false) := by
  intro h
  exact ha (label_injective G (h.trans (label_zero G).symm))

/-- Lemma 10.4, with coordinate space R ⊕ (V × Fin 4). -/
theorem lemma_10_4 (G : Rows R V) :
    ∃ l : Var G → Coord R V → Bool,
      l .zero = (fun _ => false) ∧
      (∀ a, a ≠ .zero → l a ≠ (fun _ => false)) ∧
      (∀ a b, l a = l b → a = b) ∧
      (∀ a b c, Triple G a b c → ∀ x, l c x = (l a x ^^ l b x)) :=
  ⟨label G, label_zero G, fun _ => label_nonzero G, fun _ _ => label_injective G,
    fun _ _ _ => Triple.xor⟩

end
end PZK.Labels
