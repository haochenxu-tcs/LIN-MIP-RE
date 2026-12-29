import TestRun

/-!
# A concrete representation of compact tests

Using a disjoint sum of lists makes the equality operation on complete
tests executable whenever equality of letters is executable. Nothing
depends on a numbering of the abstract test space. A deterministic pass
computes the number of bits needed before the random bits are drawn.
-/

namespace PZK.TestRun
open LinearTest LinearTest.Parity PZK.TestResample

variable {I R : Type} {t : ℕ}

abbrev Code (I : Type) :=
  Test.W I ⊕ (List (Test.Port I) ⊕ Test.W I × Test.W I)

def encode : Test I → Code I
  | .raw a => .inl a
  | .mask q => .inr (.inl q)
  | .second a b => .inr (.inr (a,b))

def read : Code I → Test I
  | .inl a => .raw a
  | .inr (.inl q) => .mask q
  | .inr (.inr (a,b)) => .second a b

theorem read_encode (a : Test I) : read (encode a) = a := by cases a <;> rfl

theorem encode_injective : Function.Injective (encode (I:=I)) :=
  Function.LeftInverse.injective read_encode

/-- Cost of traversing one test, with a charge of w per letter.
Words include an end marker. Polarities and constructor tags are charged
separately. -/
def size (w : ℕ) : Code I → ℕ
  | .inl a => 2 + a.length * (w+2)
  | .inr (.inl q) => 2 + (q.map (fun a => 3 + a.1.length * (w+2))).sum
  | .inr (.inr (a,b)) => 4 + a.length * (w+2) + b.length * (w+2)

def width (n L w : ℕ) := 4 + (n+2)*(3 + L*(w+2))

theorem size_le (a : Test I) (w : ℕ) {n L : ℕ} (ha : Test.Bounded n L a) :
    size w (encode a) ≤ width n L w := by
  unfold width
  rw [Nat.add_mul]
  cases a with
  | raw a =>
    have h := Nat.mul_le_mul_right (w+2) (show a.length ≤ L from ha)
    simp only [encode,size]
    omega
  | second a b =>
    have h := Nat.mul_le_mul_right (w+2) (show a.length ≤ L from ha.1)
    have h' := Nat.mul_le_mul_right (w+2) (show b.length ≤ L from ha.2)
    simp only [encode,size]
    omega
  | mask q =>
    have h (l : List (Test.Port I)) (hp : ∀ a ∈ l, a.1.length ≤ L) :
        (l.map (fun a => 3 + a.1.length*(w+2))).sum ≤ l.length * (3 + L*(w+2)) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (hp a List.mem_cons_self)) _) (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)))
    have hh := (h q ha.2).trans (Nat.mul_le_mul_right _ ha.1)
    simp only [encode,size]
    omega

section Prepass
variable [DecidableEq R] (src : Bits t → R × ℕ) (w : ℕ)

def countBits : ℕ × ℕ :=
  let all := calls src
  let p := ResampleList.prepare w (all.map Prod.fst)
  (p.1.1,(all.map Prod.snd).sum + overhead (2^t) w + p.2)

theorem countBits_eq :
    (countBits src w).1 = ResampleList.bits (words src) := by
  change (ResampleList.prepare w (words src)).1.1 = _
  rw [ResampleList.prepare_eq]

theorem countBits_le (c : ℕ) (hc : ∀ z, (src z).2 ≤ c) :
    (countBits src w).2 ≤ budget (2^t) w c := by
  have h := ResampleList.prepare_le w (words src)
  rw [words_length] at h
  have h' := callCost_le src w c hc
  apply Nat.add_le_add _ (h.trans (show ResampleList.prepareCost (2^t) w ≤
      ResampleList.clock (2^t) w from (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
  exact (Nat.add_le_add_right (Nat.le_add_right _ (initial src).2) _).trans h'

end Prepass

variable [DecidableEq I] (src : Bits t → Test I × ℕ) (w : ℕ)

def coded (z : Bits t) := (encode (src z).1,(src z).2)

def prepare := countBits (coded src) w

def choose (z : Binary.B) : Test I × ℕ :=
  let a := run (coded src) w z
  (read a.1.2,a.2)

theorem prepare_eq (v : Bits t → Test I) (h : ∀ z, (src z).1 = v z) :
    (prepare src w).1 = Nat.clog 2 (m v) + 1 :=
  (countBits_eq _ _).trans (tape (coded src) v encode_injective (fun z => congrArg encode (h z)))

theorem choose_eq (v : Bits t → Test I) (h : ∀ z, (src z).1 = v z)
    (z : Bits (Nat.clog 2 (m v) + 1)) :
    (choose src w (List.ofFn z)).1 = compact v z := by
  change read (run (coded src) w (List.ofFn z)).1.2 = _
  rw [run_exact _ _ v encode_injective (fun z => congrArg encode (h z))]
  exact read_encode _

theorem both_le (c : ℕ) (hc : ∀ z, (src z).2 ≤ c)
    (z : Binary.B) (hz : z.length = (prepare src w).1) :
    (prepare src w).2 + (choose src w z).2 ≤ 2 * budget (2^t) w c := by
  rw [two_mul]
  exact Nat.add_le_add (countBits_le _ _ c hc)
    (run_le (coded src) w c hc z (hz.trans (countBits_eq _ _)))

end PZK.TestRun

namespace PZK.TestRun
open LinearTest LinearTest.Parity PZK.TestResample

theorem width_bounded (n L : ℕ) {W : Word → ℕ} (hw : Binary.Bounded W) :
    Binary.Bounded (fun x => width n L (W x)) := by
  have hk (a : ℕ) : Binary.Bounded (fun _ => a) := ⟨a,0,fun _ => by simp⟩
  exact (hk 4).add (((hk 3).add ((hw.add (hk 2)).scale L)).scale (n+2))

/-- The random bits can be requested after the first deterministic pass.
The cost charges both passes, including a second enumeration of the source. -/
theorem two_pass {I : Word → Type} [∀ x, DecidableEq (I x)]
    {T W C : Word → ℕ} {n L : ℕ}
    (v : ∀ x, Bits (T x) → Test (I x)) (hv : ∀ x z, Test.Bounded n L (v x z))
    (src : ∀ x, Bits (T x) → Test (I x) × ℕ)
    (hs : ∀ x z, (src x z).1 = v x z) (hc : ∀ x z, (src x z).2 ≤ C x)
    (ht : Binary.Bounded (fun x => 2^(T x))) (hw : Binary.Bounded W) (hb : Binary.Bounded C) :
    ∃ a d : ℕ, ∀ x,
      let w := width n L (W x)
      (∀ z, size (W x) (encode (v x z)) ≤ w) ∧
      (prepare (src x) w).1 = Nat.clog 2 (m (v x)) + 1 ∧
      ∀ z : Bits (Nat.clog 2 (m (v x)) + 1),
        (choose (src x) w (List.ofFn z)).1 = compact (v x) z ∧
        (prepare (src x) w).2 + (choose (src x) w (List.ofFn z)).2 ≤ a * (x.length+1)^d := by
  obtain ⟨a,d,h⟩ := (budget_bounded ht (width_bounded n L hw) hb).scale 2
  refine ⟨a,d,fun x => ?_⟩
  have he := prepare_eq (src x) (width n L (W x)) (v x) (hs x)
  exact ⟨fun z => size_le _ _ (hv x z),he,fun z => ⟨choose_eq _ _ _ (hs x) z,
    (both_le _ _ _ (hc x) _ (List.length_ofFn.trans he.symm)).trans (h x)⟩⟩

end PZK.TestRun
