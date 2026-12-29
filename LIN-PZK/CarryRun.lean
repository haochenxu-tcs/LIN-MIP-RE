import CarryHonest
import LinearTest.RunPerfect

/-!
# Finite-alphabet carry checks

The Boolean predicates use only integer arithmetic on the four reported
bins, with the fourth argument present even for a zero carry. Their failure
rates are exactly the scalar comparison errors for each parameter law.
-/
namespace PZK.Carry
open LinearTest LinearTest.Run Finset
open LinearTest.Coefficient (Near delta OnGrid)
open scoped BigOperators

variable {L M : ℕ} {Ω : Type}

abbrev Bins (M : ℕ) := ZMod M → CircleBin

noncomputable def unpack (U : Bins M) : ZMod M → ℝ := fun t => real (circ (U t))

noncomputable def pack (f : ZMod M → ℝ) : Bins M := encodeCircle ∘ f

theorem unpack_pack {f : ZMod M → ℝ} (h : ∀ t, OnGrid (f t)) : unpack (pack f) = f :=
  funext fun t => circle_rt (h t)

theorem unpack_grid (U : Bins M) (t : ZMod M) : OnGrid (unpack U t) := by
  refine ⟨circ (U t),Int.natCast_nonneg _,?_,rfl⟩
  change ((U t).val : ℤ) < 1125899906842624
  exact_mod_cast (U t).isLt

theorem unpack_injective : Function.Injective (unpack (M := M)) := by
  intro U V h
  funext t
  have he := congrFun h t
  simp only [unpack,real,div_left_inj' Run.base_pos.ne',circ] at he
  apply Fin.ext
  exact_mod_cast he

theorem pack_unpack (U : Bins M) : pack (unpack U) = U :=
  unpack_injective (unpack_pack (unpack_grid U))

theorem unpack_honest (M : ℕ) (x : ℝ) : unpack (pack (honest M x)) = honest M x :=
  unpack_pack (honest_grid x)

def carryTest (u v w b : CircleBin) (k : ℕ) : Bool :=
  approx (circ u + circ v - circ w - (k : ℤ) * circ b)

theorem carryTest_iff (u v w b : CircleBin) (k : ℕ) :
    carryTest u v w b k = true ↔ Near (10 * delta)
      (real (circ u) + real (circ v) - real (circ w) - k * real (circ b)) := by
  have he : real (circ u + circ v - circ w - (k : ℤ) * circ b) =
      real (circ u) + real (circ v) - real (circ w) - k * real (circ b) := by
    rw [real_sub,real_sub,real_add,real_mul,Int.cast_natCast]
  rw [← he]
  exact ⟨approx_ok,approx_of⟩

variable [NeZero L]

def addTest (Z : ZMod L → Bins M) (B : Bins M) (c : Ω → ZMod L)
    (p : Ω × ZMod L × ZMod M) : Bool :=
  let a := p.2.1
  let b := c p.1
  let t := p.2.2
  carryTest (Z a t) (Z b t) (Z (a+b) t) (B t) (carry a b)

def incTest (Z : ZMod L → Bins M) (U B : Bins M) (p : ZMod L × ZMod M) : Bool :=
  let a := p.1
  let t := p.2
  carryTest (Z a t) (U t) (Z (a+1) t) (B t) ((a.val + 1)/L)

variable [NeZero M] [Fintype Ω]

theorem add_rate (Z : ZMod L → Bins M) (B : Bins M) (c : Ω → ZMod L) :
    rate (addTest Z B c) = addProbeError (fun a => unpack (Z a)) (unpack B) c := by
  simp only [rate,mean_pair,addTest,carryTest_iff,addProbeError,comparison,unpack]

theorem inc_rate (Z : ZMod L → Bins M) (U B : Bins M) :
    rate (incTest Z U B) = incProbeError (fun a => unpack (Z a)) (unpack U) (unpack B) := by
  simp only [rate,mean_pair,incTest,carryTest_iff,incProbeError,comparison,unpack]

omit [Fintype Ω] in
theorem honest_pointwise (M : ℕ) [NeZero M] (d : ℝ) (c : Ω → ZMod L) :
    (∀ p, addTest (fun i => pack (honest M (values d i))) (pack (honest M (L*d))) c p) ∧
    (∀ p, incTest (fun i : ZMod L => pack (honest M (values d i)))
      (pack (honest M d)) (pack (honest M (L*d))) p) := by
  have hc {u v w D : ℝ} {k : ℕ} (hk : k ≤ 1) (he : u + v = w + k * D) (t : ZMod M) :
      carryTest (pack (honest M u) t) (pack (honest M v) t) (pack (honest M w) t)
        (pack (honest M D) t) k := by
    rw [carryTest_iff]
    change Near _ (unpack (pack (honest M u)) t + unpack (pack (honest M v)) t -
      unpack (pack (honest M w)) t - k * unpack (pack (honest M D)) t)
    simp only [unpack_honest]
    exact z1 (honest_comparison M hk he).le t
  exact ⟨fun p => hc (carry_le_one _ _) (honest_add d _ _) _,
    fun p => hc (increment_le_one _) (honest_inc d _) _⟩

end PZK.Carry
