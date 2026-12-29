import Std

/-!
The row names and global variable names of §10.1.  Indices start at zero.
`Var G` is an ambient type. Only variables occurring in the selected rows
are public. In particular we use the same pair name in different blocks,
even when the two shares occur in opposite orders.
-/

namespace PZK.Labels

structure Rows (R V : Type) where
  k : R → Nat
  pos : ∀ r, 0 < k r
  entry : ∀ r, Fin (k r) → V
  inj : ∀ r i j, entry r i = entry r j → i = j

abbrev Share (V : Type) := V × Fin 5

structure Distinct (V : Type) where
  fst : Share V
  snd : Share V
  ne : fst ≠ snd

def pairSetoid (V : Type) : Setoid (Distinct V) where
  r x y := x.fst = y.fst ∧ x.snd = y.snd ∨ x.fst = y.snd ∧ x.snd = y.fst
  iseqv := by
    constructor
    · exact fun _ => Or.inl ⟨rfl, rfl⟩
    · rintro x y (⟨h, k⟩ | ⟨h, k⟩)
      · exact Or.inl ⟨h.symm, k.symm⟩
      · exact Or.inr ⟨k.symm, h.symm⟩
    · rintro x y z (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩)
      · exact Or.inl ⟨a.trans c, b.trans d⟩
      · exact Or.inr ⟨a.trans c, b.trans d⟩
      · exact Or.inr ⟨a.trans d, b.trans c⟩
      · exact Or.inl ⟨a.trans d, b.trans c⟩

abbrev Pair (V : Type) := Quotient (pairSetoid V)

variable {R V : Type}

def mkPair (s t : Share V) (h : s ≠ t) : Pair V :=
  Quotient.mk (pairSetoid V) ⟨s, t, h⟩

theorem mkPair_swap (s t : Share V) (h : s ≠ t) :
    mkPair s t h = mkPair t s (Ne.symm h) :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

abbrev Index (G : Rows R V) (r : R) := Fin (5 * G.k r)

def atIndex (G : Rows R V) (r : R) (i : Index G r) : Share V :=
  (G.entry r ⟨i.val % G.k r, Nat.mod_lt _ (G.pos r)⟩,
   ⟨i.val / G.k r, (Nat.div_lt_iff_lt_mul (G.pos r)).mpr i.isLt⟩)

theorem atIndex_inj (G : Rows R V) (r : R) {i j : Index G r} :
    atIndex G r i = atIndex G r j → i = j := by
  intro h
  have hv : i.val % G.k r = j.val % G.k r :=
    congrArg Fin.val (G.inj r _ _ (congrArg Prod.fst h))
  have ht : i.val / G.k r = j.val / G.k r :=
    congrArg (fun x => x.2.val) h
  apply Fin.ext
  calc
    i.val = i.val % G.k r + G.k r * (i.val / G.k r) := (Nat.mod_add_div _ _).symm
    _ = j.val % G.k r + G.k r * (j.val / G.k r) := by rw [hv, ht]
    _ = j.val := Nat.mod_add_div _ _

def nextIndex (G : Rows R V) (r : R) (i : Index G r) : Index G r :=
  if h : i.val + 1 < 5 * G.k r then ⟨i.val + 1, h⟩
  else ⟨0, Nat.mul_pos (by decide) (G.pos r)⟩

theorem nextIndex_ne (G : Rows R V) (r : R) (i : Index G r) :
    nextIndex G r i ≠ i := by
  intro h
  have pos := G.pos r
  unfold nextIndex at h
  split at h <;> have he := congrArg Fin.val h <;> simp only at he <;> omega

inductive Var (G : Rows R V) where
  | zero
  | single (s : Share V)
  | pair (d : Pair V)
  | cycle (r : R) (i : Index G r)

def pairVar {G : Rows R V} (s t : Share V) (h : s ≠ t) : Var G :=
  .pair (mkPair s t h)

/-- The three entries other than the fixed zero. Order is as in (200), (201). -/
inductive Triple (G : Rows R V) : Var G → Var G → Var G → Prop where
  | cycle (r : R) (i : Index G r) :
    Triple G (.cycle r i) (.single (atIndex G r i)) (.cycle r (nextIndex G r i))
  | pair (r : R) (i j : Index G r) (h : i.val < j.val) :
    Triple G (.single (atIndex G r i)) (.single (atIndex G r j))
      (pairVar (atIndex G r i) (atIndex G r j)
        (fun e => (Nat.ne_of_lt h) (congrArg Fin.val (atIndex_inj G r e))))

theorem Triple.distinct {G : Rows R V} {a b c : Var G} (h : Triple G a b c) :
    a ≠ .zero ∧ b ≠ .zero ∧ c ≠ .zero ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  cases h with
  | cycle r i =>
    refine ⟨(by intro e; cases e), (by intro e; cases e), (by intro e; cases e), (by intro e; cases e), ?_, (by intro e; cases e)⟩
    intro e
    have he : i = nextIndex G r i := eq_of_heq (Var.cycle.inj e).2
    exact nextIndex_ne G r i he.symm
  | pair r i j h =>
    refine ⟨(by intro e; cases e), (by intro e; cases e), (by intro e; cases e), ?_, (by intro e; cases e), (by intro e; cases e)⟩
    intro e
    exact Nat.ne_of_lt h (congrArg Fin.val (atIndex_inj G r (Var.single.inj e)))

end PZK.Labels
