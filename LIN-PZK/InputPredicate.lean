import PrimeCode
import LinearTest.BinaryHardwire
import Mathlib.NumberTheory.Bertrand
/-!
A fixed local relation for binding integers to their encoded symbols.

We use a prime between N and 2N, so a symbol fits in nine radix-L
digits. The code rate and the number of tests are unchanged. The chosen
prime is uniquely determined by N. The finite test for a symbol is
primitive recursive, with a separate semidecision for the program.
-/
noncomputable section
namespace PZK.Input
set_option Elab.async false
set_option maxRecDepth 300
open LinearTest.Reduction Primrec Finset

def modulus (N : ℕ) := Nat.findGreatest Nat.Prime (2*N)

theorem modulus_spec {N : ℕ} (h : 0 < N) :
    Nat.Prime (modulus N) ∧ N < modulus N ∧ modulus N ≤ 2*N := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul N h.ne'
  exact ⟨Nat.findGreatest_spec hu hp,hl.trans_le (Nat.le_findGreatest hu hp),
    Nat.findGreatest_le _⟩

theorem prime_pr : PrimrecPred Nat.Prime := by
  let bad := fun n m : ℕ => 2 ≤ m ∧ m < n ∧ n % m = 0
  have hb : PrimrecRel bad := by
    exact (nat_le.comp (const 2) snd).and
      ((nat_lt.comp snd fst).and (Primrec.eq.comp (nat_mod.comp fst snd) (const 0)))
  refine ((nat_le.comp (const 2) Primrec.id).and
    (Primrec.eq.comp (nat_findGreatest Primrec.id hb) (const 0))).of_eq ?_
  intro n
  rw [Nat.findGreatest_eq_zero_iff, Nat.prime_def_lt']
  exact and_congr_right fun _ => ⟨fun h m hm he hd =>
    h (by omega : 0 < m) he.le ⟨hm,he,Nat.mod_eq_zero_of_dvd hd⟩,
    fun h m _ _ g => h m g.1 g.2.1 (Nat.dvd_of_mod_eq_zero g.2.2)⟩

theorem modulus_pr : Primrec modulus := by
  have hp : PrimrecRel (fun _ n : ℕ => Nat.Prime n) := prime_pr.comp snd
  exact nat_findGreatest (nat_mul.comp (const 2) Primrec.id) hp

theorem power_pr : Primrec₂ (fun x y : ℕ => x ^ y) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

section
variable {α : Type} [Primcodable α]

theorem sum_pr {f : α → ℕ → ℕ} (hf : Primrec₂ f)
    {k : α → ℕ} (hk : Primrec k) : Primrec fun a => ∑ i ∈ range (k a), f a i := by
  let g := fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1
  have hg : Primrec₂ g := Primrec₂.mk (nat_add.comp (snd.comp snd) (hf.comp fst (fst.comp snd)))
  refine (nat_rec' hk (const 0) hg).of_eq fun a => ?_
  generalize k a = n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih]

theorem eval_pr {N p k Y j : α → ℕ} (hN : Primrec N) (hp : Primrec p)
    (hk : Primrec k) (hY : Primrec Y) (hj : Primrec j) :
    Primrec fun x => Message.evalNat (N x) (p x) (k x) (Y x) (j x) :=
  by
    unfold Message.evalNat
    have hh : Primrec₂ (fun x i => (Y x / N x ^ i % N x) * j x ^ i) := by
      unfold Primrec₂
      exact nat_mul.comp (nat_mod.comp
        (nat_div.comp (hY.comp fst) (power_pr.comp (hN.comp fst) snd))
        (hN.comp fst)) (power_pr.comp (hj.comp fst) snd)
    exact nat_mod.comp (sum_pr hh hk) hp

theorem fixed_sum_pr {n : ℕ} {f : α → Fin n → ℕ} (h : ∀ i, Primrec (fun x => f x i)) :
    Primrec fun x => ∑ i, f x i := by
  suffices ∀ t : Finset (Fin n), Primrec fun x => ∑ i ∈ t, f x i from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := α) 0)
  | @insert a t ha ih => simpa only [sum_insert ha] using nat_add.comp (h a) ih
end

abbrev Tuple := Fin 19 → ℕ
def pos (i : Fin 8) : Fin 19 := ⟨2+i.val,by omega⟩
def sym (i : Fin 9) : Fin 19 := ⟨10+i.val,by omega⟩
def read {n : ℕ} (a : Fin n → Fin 19) (x : Tuple) := ∑ i, x (a i) * x 1 ^ i.val
def symbol (L Y j : ℕ) := Message.evalNat (L^8) (modulus (L^8)) (L^8/2) Y j
def valid (x : Tuple) : Prop :=
  x 0 < (x 1 ^ 8) ^ (x 1 ^ 8 / 2) ∧ read sym x = symbol (x 1) (x 0) (read pos x)
instance : DecidablePred valid := fun x => by unfold valid; infer_instance
def Halt (Y : ℕ) := ((decodeProgram Y).eval 0).Dom
def R (x : Tuple) : Prop := valid x ∧ Halt (x 0)

theorem at_pr (i : Fin 19) : Primrec fun x : Tuple => x i :=
  fin_app.comp Primrec.id (const i)

theorem read_pr {n : ℕ} (a : Fin n → Fin 19) : Primrec (read a) := by
  unfold read
  apply fixed_sum_pr
  exact fun i => nat_mul.comp (at_pr _) (power_pr.comp (at_pr _) (const _))

theorem valid_pr : PrimrecPred valid := by
  have hN := power_pr.comp (at_pr 1) (const 8)
  have hk := nat_div.comp hN (const 2)
  have hs : Primrec (fun x : Tuple => symbol (x 1) (x 0) (read pos x)) := by
    unfold symbol
    apply eval_pr hN (modulus_pr.comp hN) hk (at_pr 0) (read_pr pos)
  exact ((nat_lt.comp (at_pr 0) (power_pr.comp hN hk)).and
    (Primrec.eq.comp (read_pr sym) hs)).of_eq (fun _ => Iff.rfl)

theorem check_and_run {α : Type} [Primcodable α] {P : α → Prop} [DecidablePred P]
    {Y : α → ℕ} (hp : PrimrecPred P) (hy : Primrec Y) :
    REPred fun x => P x ∧ Halt (Y x) := by
  unfold PrimrecPred at hp
  have hc := Nat.Partrec.Code.eval_part.comp (decodeProgram_pr.to_comp.comp hy.to_comp)
    (Computable.const 0)
  refine (Partrec.cond hp.to_comp hc Partrec.none).dom_re.of_eq fun x => ?_
  by_cases h : P x
  · simp only [h,decide_true,cond_true,true_and,Halt]
  · simp only [h,decide_false,cond_false,false_and]
    exact Iff.rfl

theorem enumerable : REPred R := check_and_run valid_pr (at_pr 0)

end PZK.Input
