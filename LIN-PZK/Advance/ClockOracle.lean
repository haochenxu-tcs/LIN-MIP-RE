import Advance.ClockComplete

/-! A uniform oracle for the complete incident list, obtained by setting
the incidence coins to each of their four possible values. -/
noncomputable section
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 1500000
namespace LinearTest.Time.Clock
open Parity Encode Structural Primrec
open scoped Classical

variable {t k m s b L : ℕ} {I : Type}

def replace (c : Digits 2) (z : Random m t k s b) : Random m t k s b :=
  ((z.1.1,z.1.2.1,c),z.2)

def reset (t k s b : ℕ) (c : Digits 2) : Program (Input t k s b) (Input t k s b) :=
  .scanL true fun first a =>
    (false,if first then (a.1,a.2.1,a.2.2.1,a.2.2.2.1,c) else a)

theorem reset_ok (c : Digits 2) (z : Random m t k s b) (d : Digits m) :
    (reset t k s b c).eval m (start d z) = start d (replace c z) := by
  let f := fun first (a : Input t k s b) =>
    (false,if first = true then (a.1,a.2.1,a.2.2.1,a.2.2.2.1,c) else a)
  have hu (n : ℕ) (x : Bus (Input t k s b) n) : scan f n false x = x := by
    induction n with
    | zero => exact funext fun i => Fin.elim0 i
    | succ n ih =>
      rw [scan]
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact congrFun (ih (drop x)) j
  cases m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n =>
    change scan f (n+1) true _ = _
    rw [scan]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      refine (congrFun (hu _ (drop (start d z))) j).trans ?_
      simp [drop,start,replace]

variable (p : ℕ) [Fact p.Prime] (q : Device p t k L b I)

def two (j : Fin 4) : Digits 2 := (Flat.bitsEquiv 2).symm j

theorem column_two (j : Fin 4) : column false (two j) = j := by
  apply Fin.ext
  change read (two j) = _
  rw [read_bits,two,Equiv.apply_symm_apply]

def ask (j : Fin 4) : Device p t k L b I :=
  (reset t k (slots p) b (two j)).seq q

def query (d : Digits m) (z : Random m t k (slots p) b) (j : Fin 4) :=
  transcript p (ask p q j) d z

theorem query_eq (d : Digits m) (z : Random m t k (slots p) b) (j : Fin 4) :
    query p q d z j = transcript p q d (replace (two j) z) := by
  simp only [query,transcript,ask,Program.execute_spec,Program.buffer_eq,Program.eval,reset_ok]

theorem query_law (d : Digits m) (x : Fields (span p (Runtime.width m t k)) b)
    (c : Digits 2) (j : Fin 4) :
    query p q d (deal p m t k b (x,c)) j =
      transcript p q d (deal p m t k b (x,two j)) := by
  rw [query_eq];rfl

theorem query_pr (e : List Bool → ℕ) (he : Primrec e) {Z : Type} [Primcodable Z]
    (u : OutCol p t k L b I → Z) :
    Primrec₂ (fun x : List Bool => fun r : ℕ => fun j : Fin 4 =>
      List.ofFn (fun i => u (query p q (digits (e x))
        (random _ t k (slots p) b (fun v => Flat.bits r v.val)) j i))) := by
  apply Primrec₂.mk
  apply fin_curry.mpr
  apply Primrec₂.swap
  apply fin_curry₁.mpr
  intro j
  refine ((table_pr p (ask p q j) e he u).comp fst snd).of_eq ?_
  intro a
  simp only [communicate_eq,query]

theorem query_cost (d : Digits m) (z : Bits (count m t k (slots p) b)) (j : Fin 4) :
    (communicate p (ask p q j) d z).2 = (communicate p q d z).2 + 2*(m+1) := by
  simp only [communicate,Program.execute_spec,deliver,ask,reset,Program.time,Program.pass]
  omega

end LinearTest.Time.Clock
