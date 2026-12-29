import Recovery.HonAlphabet

/-! # Uniform finite structural samplers

Only the extra tests vary between choices of system. The tuple, the
centrality tests, and the two conjugation laws for every mover are
constructed in this file. Tape padding and the word bound are constant
across all instances.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000
namespace LinearTest.Hon
open Draw Test Words BitGame
open scoped Classical

structure Family (r k : ℕ) (O J : Type) where
  plan : ℕ → Plan r k O
  e : ∀ i, J ≃ (plan i).J
  zero : ∀ i, (plan i).t = 0

structure System (r k : ℕ) (J H : Type) where
  X : Type
  [fx : Fintype X]
  extra : X → Test (Native r J H)
  sz : ℕ
  bound : ∀ x, Test.Bounded k sz (extra x)

namespace System
attribute [instance] fx
variable {r k : ℕ} {O J H : Type} [Fintype J] [Fintype H]
  (A : System r k J H) (B : Family r k O J)

abbrev Index := Slot (Outer r J H) ⊕ (Mover r J H × Slot (Outer r J H) × Bool) ⊕ A.X

def time : ℕ := Fintype.card A.Index

abbrev pad (i : ℕ) := padded A.time (Aux r J H) (B.plan i)

def roster : Plan.Roster (A.pad B) where
  D := Native r J H
  K := Slot (Outer r J H)
  U := A.X
  inner a i := translate (B.e i) a
  g j i := translate (B.e i) (keyName j)
  mark := none
  name i := reserveName A.time (H ⊕ Key (Outer r J H)) (B.plan i)
  rewrite := Hon.rewrite
  extra x i := send (translate (B.e i)) (A.extra x)
  select _ _ := true

private def maximum {I : Type} [Fintype I] (f : I → ℕ) := Finset.univ.sup f
private theorem bound_maximum {I : Type} [Fintype I] (f : I → ℕ) (x : I) :
    f x ≤ maximum f := Finset.le_sup (f := f) (Finset.mem_univ x)

def rewLen (r : ℕ) (J H : Type) [Fintype J] [Fintype H] :=
  maximum fun x : Mover r J H × Slot (Outer r J H) × Bool =>
    (Hon.rewrite x.1 x.2.1 x.2.2).length

private theorem rewLen_bound (a : Mover r J H) (j : Slot (Outer r J H)) (s : Bool) :
    (Hon.rewrite a j s).length ≤ rewLen r J H :=
  bound_maximum (fun x : Mover r J H × Slot (Outer r J H) × Bool =>
    (Hon.rewrite x.1 x.2.1 x.2.2).length) (a,j,s)

def span (ℓ : ℕ) : ℕ := ℓ + A.sz + rewLen r J H + 1

private theorem num_aux (a b c : ℕ) : a ≤ a+b+c+1 ∧ b ≤ 2*(a+b+c+1)+3 ∧ c ≤ 2*(a+b+c+1) := by omega
theorem le_span (ℓ : ℕ) : ℓ ≤ A.span ℓ := (num_aux ℓ A.sz (rewLen r J H)).1

theorem mono {I : Type} (a : Test I) {L L' : ℕ} (h : Test.Bounded k L a) (hle : L ≤ L') :
    Test.Bounded k L' a := by
  cases a with
  | raw => exact Nat.le_trans h hle
  | mask => exact ⟨h.1,fun x hx => (h.2 x hx).trans hle⟩
  | second => exact ⟨h.1.trans hle,h.2.trans hle⟩

theorem check (ℓ : ℕ) : (A.roster B).Checked (A.span ℓ) A.time := by
  have hall (i : ℕ) : Function.Surjective (fun a => (A.roster B).inner a i) :=
    (translate (B.e i)).surjective
  have ht (i : ℕ) : (A.pad B i).t = A.time := by
    change (B.plan i).t + A.time = A.time
    rw [B.zero i,zero_add]
  constructor
  · exact Nat.succ_pos _
  · intro i
    rw [ht]
    have h : A.time < 2^A.time := Nat.lt_two_pow_self
    exact h.le
  · exact fun i => (ht i).le
  · intro a j s
    exact (rewLen_bound (r:=r) (J:=J) (H:=H) a j s).trans (num_aux ℓ A.sz (rewLen r J H)).2.2
  · intro x i
    exact mono _ (send_bounded (translate (B.e i)) _ (A.bound x)) (num_aux ℓ A.sz (rewLen r J H)).2.1
  · exact fun i j _ => hall i j
  · exact fun i _ _ _ a _ => hall i a.1

def presentation (ℓ : ℕ) : Plan.Presentation (A.pad B) (A.span ℓ) :=
  (A.roster B).presentation (A.check B ℓ)

theorem mark (ℓ i : ℕ) : (A.presentation B ℓ).y i = .inl none := rfl

end System
end LinearTest.Hon

