import LinearTest.EffectiveTable

/-!
# Binary tapes and parity checks in P §6

Index 0 is the least significant digit. All input bits above the tape
length are ignored. Tape length zero is allowed and gives one tape.
-/
noncomputable section
namespace LinearTest.Flat
open Finset Game

/-- Actual binary digit, with no restriction on the query position. -/
def bits (n i : ℕ) : Bool := n.testBit i

open Primrec in
theorem powTwo_pr : Primrec (fun k : ℕ => 2 ^ k : ℕ → ℕ) := by
  let step (_ : ℕ) (a : ℕ) := a * 2
  have hs : Primrec₂ step := Primrec₂.mk (nat_mul.comp snd (const 2))
  refine (nat_rec₁ 1 hs).of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [Nat.rec, step, pow_succ, ih]

open Primrec in
theorem bits_pr : Primrec₂ bits := by
  refine Primrec₂.mk ((Primrec.beq.comp
    (nat_mod.comp (nat_div.comp fst (powTwo_pr.comp snd)) (const 2)) (const 1)).of_eq ?_)
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [bits, Nat.testBit_to_div_mod]

private theorem bit_bijective (k : ℕ) :
    Function.Bijective (fun (n : Fin (2 ^ k)) (i : Fin k) => bits n.val i.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Fintype.card_fun]⟩
  intro n m h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    simp [Nat.testBit_to_div_mod, Nat.div_eq_of_lt (n.isLt.trans_le hk),
      Nat.div_eq_of_lt (m.isLt.trans_le hk)]

/-- Integer indices enumerate every Boolean vector exactly once. -/
def bitsEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.ofBijective _ (bit_bijective k)).symm

@[simp] theorem bitsEquiv_apply {k : ℕ} (a : Fin k → Bool) (i : Fin k) :
    bits (bitsEquiv k a).val i.val = a i :=
  congrFun ((bitsEquiv k).symm_apply_apply a) i

def bitParity (n k : ℕ) : Bool := decide ((∑ i ∈ range k, (bits n i).toNat) % 2 = 1)

@[simp] theorem bitParity_equiv {k : ℕ} (a : Fin k → Bool) :
    bitParity (bitsEquiv k a).val k = parity a := by
  unfold bitParity parity
  rw [← Fin.sum_univ_eq_sum_range]
  simp

open Primrec in
theorem bitParity_pr : Primrec₂ bitParity := by
  have toNat : Primrec Bool.toNat := by
    refine (Primrec.cond .id (const 1) (const 0)).of_eq ?_
    intro b
    cases b <;> rfl
  let step (n : ℕ) (p : ℕ × ℕ) : ℕ := p.2 + (bits n p.1).toNat
  have hs : Primrec₂ step := Primrec₂.mk
    (nat_add.comp (snd.comp snd) (toNat.comp (bits_pr.comp fst (fst.comp snd))))
  have hsum : Primrec₂ fun n k => ∑ i ∈ range k, (bits n i).toNat := by
    refine (nat_rec (const 0) hs).of_eq fun n k => ?_
    induction k with
    | zero => simp
    | succ k ih => simp only [Nat.rec, step, sum_range_succ, ih]
  refine Primrec₂.mk ((Primrec.beq.comp
    (nat_mod.comp (hsum.comp fst snd) (const 2)) (const 1)).of_eq ?_)
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [bitParity]

/-- Total computability of the three sizes, sampler, and row descriptions.
The sampler receives the indicated low digits of a natural number. Extension
values for out-of-range rows and ports may be chosen arbitrarily. -/
structure ClockAccess {X : Type} [Primcodable X] (G : X → Game.LCS) : Prop where
  rows : Computable fun x => (G x).rows
  vars : Computable fun x => (G x).vars
  tape : Computable fun x => (G x).tape
  draw : Computable fun p : X × ℕ => ((G p.1).draw (fun i => bits p.2 i.val)).val
  arity : ∃ f : X × ℕ → ℕ, Computable f ∧
    ∀ (x : X) (r : Fin (G x).rows), f (x, r.val) = (G x).arity r
  port : ∃ f : X × ℕ × ℕ → ℕ, Computable f ∧
    ∀ (x : X) (r : Fin (G x).rows) (i : Fin ((G x).arity r)),
      f (x, r.val, i.val) = ((G x).port r i).val
  rhs : ∃ f : X × ℕ → Bool, Computable f ∧
    ∀ (x : X) (r : Fin (G x).rows), f (x, r.val) = (G x).rhs r

open Computable in
/-- Compile random tapes, answer vectors and the two conjuncts of the
verifier into numerical tables. Different tapes sampling the same row
remain separate indices. -/
theorem clock_table {X : Type} [Primcodable X] {G : X → Game.LCS} (h : ClockAccess G) :
    ∃ t : X → Table, Effective t ∧ ∀ x, Nonempty (Fits (G x) (t x)) := by
  obtain ⟨ar, har, ear⟩ := h.arity
  obtain ⟨po, hpo, epo⟩ := h.port
  obtain ⟨rh, hrh, erh⟩ := h.rhs
  let t (x : X) : Table := {
    rows := (G x).rows
    vars := (G x).vars
    tapes := 2 ^ (G x).tape
    draw := fun n => ((G x).draw fun i => bits n i.val).val
    arity := fun r => ar (x, r)
    port := fun r i => po (x, r, i)
    answers := fun r => 2 ^ ar (x, r)
    accept := fun r i a b => (bitParity a (ar (x, r)) == rh (x, r)) && (bits a i == b) }
  refine ⟨t, ⟨h.rows, h.vars, powTwo_pr.to_comp.comp h.tape, h.draw, har, hpo,
    powTwo_pr.to_comp.comp har, ?_⟩, ?_⟩
  · have hx : Computable fun p : X × ℕ × ℕ × ℕ × Bool => (p.1, p.2.1) :=
      fst.pair (fst.comp snd)
    have ha : Computable fun p : X × ℕ × ℕ × ℕ × Bool => p.2.2.2.1 :=
      fst.comp (snd.comp (snd.comp snd))
    exact Primrec.and.to_comp.comp
      (Primrec.beq.to_comp.comp (bitParity_pr.to_comp.comp ha (har.comp hx)) (hrh.comp hx))
      (Primrec.beq.to_comp.comp (bits_pr.to_comp.comp ha (fst.comp (snd.comp snd)))
        (snd.comp (snd.comp (snd.comp snd))))
  · intro x
    let ans (r : Fin (G x).rows) : Game.Answer (G x) r ≃ Fin ((t x).answers r.val) :=
      (bitsEquiv ((G x).arity r)).trans
        (finCongr (congrArg (fun n : ℕ => 2 ^ n) (ear x r).symm))
    refine ⟨⟨rfl, rfl, bitsEquiv (G x).tape, ans, ?_, ear x, epo x, ?_⟩⟩
    · intro u
      simp [t]
    · intro r i a b
      change ((bitParity (bitsEquiv _ a).val (ar (x, r.val)) == rh (x, r.val)) &&
        (bits (bitsEquiv _ a).val i.val == b)) = _
      rw [ear x r, erh x r, bitParity_equiv, bitsEquiv_apply]
      rfl

open Primrec in
theorem bitsList_pr : Primrec₂ (fun (n k : ℕ) => List.ofFn fun i : Fin k => bits n i.val) := by
  have h : Primrec₂ (fun (p : ℕ × ℕ) i => bits p.1 i) :=
    Primrec₂.mk (bits_pr.comp (fst.comp fst) snd)
  refine Primrec₂.mk ((list_map (list_range.comp snd) h).of_eq fun p => ?_)
  apply List.ext_getElem <;> simp

open Computable in
/-- A computable sampler on finite lists suffices for the draw field.
Only its values at lists of the prescribed input-dependent length matter. -/
theorem draw_of_list {X : Type} [Primcodable X] {G : X → Game.LCS}
    (ht : Computable fun x => (G x).tape)
    {sample : X × List Bool → ℕ} (hs : Computable sample)
    (he : ∀ (x : X) (u : Fin (G x).tape → Bool),
      sample (x, List.ofFn u) = ((G x).draw u).val) :
    Computable fun p : X × ℕ => ((G p.1).draw (fun i => bits p.2 i.val)).val :=
  (hs.comp (fst.pair (bitsList_pr.to_comp.comp snd (ht.comp fst)))).of_eq fun _ => he _ _

end LinearTest.Flat
