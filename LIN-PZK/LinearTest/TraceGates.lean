import LinearTest.DiophBound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-! # Executing a finite list of arithmetic gates in parallel

A column consists of n base-B digits, one per evaluation of a circuit.
The digit bound is stricter than the base, preventing carry between instances.
The changing input column is the progression 0,1,...,n-1. -/
namespace LinearTest.DPRM
open Finset

def Window (n k x : ℕ) : Prop := x < base k ^ n ∧ ∀ i < n, digit (base k) x i < 2^k

theorem trace_space (k : ℕ) : 2^k + 2^k ≤ base k := by
  rw [← mul_two,← pow_succ,base]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem trace_base (k : ℕ) : 1 < base k := Nat.one_lt_two_pow (by omega)

theorem trace_lt (k : ℕ) : 2^k < base k := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have he := trace_space k
  omega

theorem pack_id_eq (n b : ℕ) (hb : 1 < b) :
    (b-1) * pack n b id + b * ones n b = n * b^n := by
  unfold ones
  induction n with
  | zero => simp
  | succ n ih =>
    have H : b - 1 + 1 = b := by omega
    rw [pack_succ,pack_succ,pow_succ]
    simp only [id_eq]
    calc
      _ = (b-1) * pack n b id + b * pack n b (fun _ => 1) +
          (b-1) * (n * b^n) + b*b^n := by ring
      _ = ((b-1)+1) * (n*b^n) + b*b^n := by rw [ih]; ring
      _ = _ := by rw [H]; ring

theorem pack_add (n b : ℕ) (x y : ℕ → ℕ) :
    pack n b (fun i => x i + y i) = pack n b x + pack n b y := by
  simp only [pack,add_mul,sum_add_distrib]

theorem trace_digits {n k v : ℕ} (h : Window n k v) :
    pack n (base k) (digit (base k) v) = v := pack_digit (trace_base k) h.1

theorem trace_window {n k : ℕ} {x : ℕ → ℕ} (hx : ∀ i < n, x i < 2^k) :
    Window n k (pack n (base k) x) := by
  have hu i hi := (hx i hi).trans (trace_lt k)
  refine ⟨pack_lt (trace_base k) hu,fun i hi => ?_⟩
  rw [digit_pack (trace_base k) hu hi]
  exact hx i hi

variable {ι α β : Type}

def Column (n k : ℕ) (w : ι → ℕ) (a : ι) (m : ℕ) : Prop :=
  m < 2^k ∧ w a = m * ones n (base k)

def Gate.Packed (n k : ℕ) (w : ι → ℕ) : Gate ι → Prop
  | .lit a m => Column n k w a m
  | .plus a b c => w c = w a + w b
  | .times a b c => Window n k (w a) ∧ Window n k (w b) ∧ Window n k (w c) ∧
      Product n k (w a) (w b) (w c)
  | .eq a b => w a = w b

def Gate.literal : Gate ι → ℕ
  | .lit _ m => m
  | _ => 0

def unpack (k : ℕ) (w : ι → ℕ) (i : ℕ) (a : ι) := digit (base k) (w a) i

theorem Column.read {n k a m : ℕ} {w : ι → ℕ} {j : ι} (h : Column n k w j m) (hi : a < n) :
    unpack k w a j = m := by
  unfold unpack
  rw [h.2,← pack_const]
  exact digit_pack (trace_base k) (fun _ _ => h.1.trans (trace_lt k)) hi

theorem Gate.read {n k : ℕ} {w : ι → ℕ} (hw : ∀ j, Window n k (w j))
    {g : Gate ι} (hg : g.Packed n k w) (i : ℕ) (hi : i < n) :
    g.Holds (unpack k w i) := by
  cases g with
  | lit a m => exact Column.read hg hi
  | eq a b => exact congrArg (fun z => digit (base k) z i) (show w a = w b from hg)
  | times a b c => exact hg.2.2.2 i hi
  | plus a b c =>
    have h i hi : digit (base k) (w a) i + digit (base k) (w b) i < base k :=
      lt_of_lt_of_le (Nat.add_lt_add ((hw a).2 i hi) ((hw b).2 i hi)) (trace_space k)
    have ht := digit_pack (trace_base k) (x := fun i =>
      digit (base k) (w a) i + digit (base k) (w b) i) h hi
    rw [pack_add,trace_digits (hw a),trace_digits (hw b),← (show w c = w a + w b from hg)] at ht
    exact ht

def columns (n k : ℕ) (x : ℕ → ι → ℕ) (a : ι) := pack n (base k) (fun i => x i a)

theorem columns_read {n k : ℕ} {x : ℕ → ι → ℕ} (hx : ∀ i < n, ∀ a, x i a < 2^k)
    {i : ℕ} (hi : i < n) (a : ι) : digit (base k) (columns n k x a) i = x i a :=
  digit_pack (trace_base k) (x := fun j => x j a) (fun j hj => (hx j hj a).trans (trace_lt k)) hi

theorem pack_ext {n b : ℕ} {x y : ℕ → ℕ} (h : ∀ i < n, x i = y i) :
    pack n b x = pack n b y := by
  unfold pack
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem Gate.write {n k : ℕ} {x : ℕ → ι → ℕ} (hx : ∀ i < n, ∀ a, x i a < 2^k)
    {g : Gate ι} (hl : g.literal < 2^k) (hg : ∀ i < n, g.Holds (x i)) :
    g.Packed n k (columns n k x) := by
  have hw (a : ι) : Window n k (columns n k x a) :=
    trace_window (x := fun i => x i a) (fun i hi => hx i hi a)
  cases g with
  | lit a m =>
    refine ⟨hl,?_⟩
    rw [← pack_const]
    exact pack_ext hg
  | eq a b => exact pack_ext hg
  | plus a b c =>
    change columns n k x c = columns n k x a + columns n k x b
    unfold columns
    rw [← pack_add]
    exact pack_ext hg
  | times a b c =>
    refine ⟨hw a,hw b,hw c,fun i hi => ?_⟩
    rw [columns_read hx hi,columns_read hx hi,columns_read hx hi]
    exact hg i hi

end LinearTest.DPRM
