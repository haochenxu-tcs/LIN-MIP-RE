import Recovery.HonModel
import LinearTest.ColorGuard
import Recovery.HonGeneration

/-! # The structural checks with fixed supports

The words do not depend on the period, the table or the machine.
Correctness of each kind of word is proved in the following modules.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J H X : Type} [Fintype J] [Fintype H]

def both (A B : System r k J H) : System r k J H where
  X := A.X ⊕ B.X
  extra := Sum.elim A.extra B.extra
  sz := max A.sz B.sz
  bound := by
    rintro (a|b)
    · exact System.mono _ (A.bound a) (le_max_left _ _)
    · exact System.mono _ (B.bound b) (le_max_right _ _)

def rawList (k : ℕ) [Fintype X] (w : X → W (Native r J H)) : System r k J H where
  X := X
  extra x := .raw (w x)
  sz := Finset.univ.sup fun x => (w x).length
  bound x := Finset.le_sup (f := fun x => (w x).length) (Finset.mem_univ x)

variable (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M p : ℕ) [Fact p.Prime] (f : (B.plan i).HonestTable V M)
  (T : Three → H → Ent (B.plan i) M p)

theorem both_valid (A C : System r k J H)
    (ha : A.Valid B i V M p f T) (hc : C.Valid B i V M p f T) :
    (both A C).Valid B i V M p f T := by
  rintro (a|c)
  · exact ha a
  · exact hc c

theorem valid_raw [Fintype X] (w : X → W (Native r J H))
    (h : ∀ x, word (Atom.orient (model B i V M p f T)) (w x) = 1) :
    (rawList k w).Valid B i V M p f T :=
  fun x => raw_identity _ _ _ _ (h x)

/-- Native label syntax for all structural letters. -/
def chartName (a : Ground r) : Native r J H := some (.inl a)
def extName (a : AnchorSet) : Native r J H := some (.inr (.inr (0,.inr a)))
def bitName (j : J) : Native r J H := some (.inr (.inl j))
def rootName (t : Three) (h : H) : Native r J H := some (.inr (.inr (t,.inl (.inl h))))
def single (x : X) : W X := [(x,true)]
def commuteWord (w : W X) (x : X) : W X := rel (w ++ single x) (single x ++ w)

section
variable {G : Type} [Group G] (u : X → G)

theorem eval_single (x : X) : word (Atom.orient u) (single x) = u x := by
  rw [single,word,word,mul_one]
  rfl

theorem eval_commute (w : W X) (x : X) (h : Commute (word (Atom.orient u) w) (u x)) :
    word (Atom.orient u) (commuteWord w x) = 1 := by
  rw [commuteWord,rel,MarkerWord.append,inv_eval,MarkerWord.append,MarkerWord.append,
    eval_single,mul_inv_eq_one]
  exact h

end

def control : Controls r → Native r J H := Sum.elim chartName extName
def order (r k p : ℕ) (J H : Type) : System r k J H :=
  rawList k (fun _ : Unit => List.replicate p (none,true))

def fixed (r k : ℕ) (J H : Type) : System r k J H :=
  rawList k (fun a : Controls r => fixWord none (single (control a)))

/-- When the mask budget allows one port, retain the color-invariance
test too. The arithmetic machine family always has a positive budget. -/
def colors (r k : ℕ) (J H : Type) : System r k J H where
  X := Controls r
  extra a := if 1 ≤ k then colorGuard (single (control a)) else .raw []
  sz := 1
  bound a := by
    split
    · exact ⟨by assumption,by simp [single]⟩
    · exact Nat.zero_le _

def splitChart (r k : ℕ) (J H : Type) : System r k J H :=
  rawList k (fun z : Ground r × AnchorSet => commuteWord (single (extName z.2)) (chartName z.1))

def bitOrder (r k : ℕ) (J H : Type) [Fintype J] : System r k J H :=
  rawList k (fun j : J => [(bitName j,true),(bitName j,true)])

def bitComm (r k : ℕ) (J H : Type) [Fintype J] : System r k J H :=
  rawList k (fun z : J × J => commuteWord (single (bitName z.1)) (bitName z.2))

def guards (k : ℕ) (H : Type) (σ : J → Shape r) : System r k J H :=
  rawList k (fun z : J × Ground r =>
    commuteWord (rename chartName (guardWord (σ z.1) z.2)) (bitName z.1))

def additions (r k : ℕ) (J H : Type) [Fintype H] [Add H] : System r k J H :=
  rawList k (fun z : Three × H × H =>
    rel [(rootName z.1 z.2.1,true),(rootName z.1 z.2.2,true)]
      (single (rootName z.1 (z.2.1 + z.2.2))))

def differences (r k : ℕ) (J H : Type) [Fintype H] : System r k J H where
  X := Three × H × H
  extra z := .second (single (rootName z.1 z.2.1)) (single (rootName z.1 z.2.2))
  sz := 1
  bound _ := ⟨le_rfl,le_rfl⟩

/-- A finite choice of genuine relations on the elementary tag and
integral chart. It may contain presentations or certificate supports. -/
structure Relators (r : ℕ) (J H : Type) where
  inner : Finset {w : W (Native r J H) // word (Atom.orient value) w = 1}
  chart : Finset {w : W (Controls r) // word (Atom.orient motion) w = 1}

def relations (k : ℕ) (R : Relators r J H) : System r k J H :=
  both (rawList k fun w : ↥R.inner => w.val.val)
    (rawList k fun w : ↥R.chart => rename control w.val.val)

end LinearTest.Hon
