import InputBinding
import AddressSize
import MessageAddress

/-!
## A single halting predicate with linearly bounded program length

The hardwired program uses the reference formalization's binary representation.
We give the code a common padded length on each input length. The scope of the
length coefficient and the address-count coefficient is the whole language.
-/
noncomputable section
namespace PZK.Input
open LinearTest.Reduction

structure Instance where
  E : ℕ
  m : ℕ
  bound : E < 2^m

namespace Instance
variable (w : Instance)

def L : ℕ := Address.side w.m

theorem large : 2 ≤ w.L := Address.side_bound w.m

instance : NeZero w.L := ⟨(lt_of_lt_of_le (by decide : 0 < 2) w.large).ne'⟩

theorem power : ∃ k : ℕ, 0 < k ∧ w.L = 2^k := Message.side_power w.m

theorem count_eq : Address.count w.m = w.L^8 := Address.count_eq w.m

theorem bound' : w.E < (w.L^8)^(w.L^8/2) := Message.input_bound w.bound

theorem honest (h : Halt w.E) (j : Fin (w.L^8)) : R (actual w.E j) :=
  actual_R w.large w.bound' h j

end Instance

/-- A single constant controls all lengths at least two. The bound is valid for
the padded hardwire encoding as well as for a literal program/input pair. -/
theorem count_affine (K n : ℕ) (hn : 2 ≤ n) :
    (Address.count (K + 60*n) : ℝ) ≤ 2048 * ((K : ℝ) + 60) * scale n := by
  let m := K + 60*n
  have hm : 2 ≤ m := by unfold m; omega
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb : 0 < bits n := zero_lt_one.trans_le (bits_one hn)
  have he : bits n ≤ bits m :=
    Real.logb_le_logb_of_le (by norm_num) hp (by exact_mod_cast (show n ≤ m by unfold m; omega))
  have hmn : (m : ℝ) ≤ ((K : ℝ) + 60) * n := by
    exact_mod_cast (show m ≤ (K+60)*n by
      have hk := Nat.le_mul_of_pos_right K (show 0 < n by omega)
      unfold m
      rw [Nat.add_mul]
      omega)
  apply (Address.upper hm).trans
  rw [mul_assoc, scale, scale, ← mul_div_assoc ((K : ℝ) + 60)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) hmn hb he) (by norm_num)

open Primrec in
theorem language {A : Word → Prop} (h : REPred A) :
    ∃ e : Word → Instance, Primrec (fun x => (e x).E) ∧ Primrec (fun x => (e x).m) ∧
      (∃ K : ℕ, 2 ≤ K ∧ ∀ x, (e x).m = K + 60 * x.length) ∧
      (∀ x, A x ↔ Halt (e x).E) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, 2 ≤ x.length →
        (Address.count (e x).m : ℝ) ≤ C * scale x.length := by
  obtain ⟨f,k,hf,hsize,hhalt⟩ := numbered_hardwire h
  let K := k + 2
  have hb (x : Word) : f x < 2^(K + 60*x.length) := by
    apply Nat.lt_log2_self.trans_le
    apply Nat.pow_le_pow_right (by decide)
    exact (hsize x).2.trans (Nat.add_le_add_right (Nat.le_add_right k 2) _)
  let e : Word → Instance := fun x => ⟨f x,K + 60*x.length,hb x⟩
  refine ⟨e,hf,nat_add.comp (const K) (nat_mul.comp (const 60) list_length),
    ⟨K,by unfold K; omega,fun _ => rfl⟩,?_,
    ⟨2048 * ((K : ℝ) + 60),by positivity,fun x hx => count_affine K _ hx⟩⟩
  intro x
  exact (hhalt x 0).symm.trans (endpoint_zero _)

end PZK.Input
