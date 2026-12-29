import CarryRun
import TupleRun
import InputRecovery
import InputTransducer

/-!
## Finite-alphabet arithmetic tests with shared exposed tables

A position test is a conjunction evaluated at eight common cyclic
coordinates. The other three forms of tests are the two addition laws
and the increment check. Sharing means literal equality of finite
tables, including on repeated digit addresses. Thus it can be enforced
by giving both occurrences the same table address.
-/
noncomputable section
namespace PZK.Input
open LinearTest Finset AddressDigits
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

structure Experiment (w : Instance) (M : ℕ) [NeZero M] where
  U : Carry.Bins M
  B : Carry.Bins M
  X : Carry.Bins M
  Z : ZMod w.L → Carry.Bins M
  D : Fin (w.L^8) → template.Candidate M

namespace Experiment
variable {w : Instance} {M : ℕ} [NeZero M] (a : Experiment w M)

instance : Finite (Experiment w M) := by
  letI := template.finite_candidate M
  exact Finite.of_injective (fun a : Experiment w M => (a.U,a.B,a.X,a.Z,a.D)) (by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    simp)

def first (j : Fin (w.L^8)) (k : Fin 19) := ((a.D j).P (.old (template.input k))).W.f

structure Shared : Prop where
  unitScale : ∀ j, ((a.D j).P .scale).W.f = a.U
  code : ∀ j, a.first j 0 = a.X
  radix : ∀ j, a.first j 1 = a.B
  position : ∀ j i, a.first j (pos i) = a.Z (digit j i)
  output : ∀ j i, a.first j (sym i) = a.Z (letter w.E j i)

def localTest (p : Fin (w.L^8) × (Run.Root M M × Run.Root M M)) : Bool :=
  (a.D p.1).accept p.2

def add := Carry.addTest a.Z a.B id
def outputAdd (i : Fin 9) := Carry.addTest a.Z a.B (fun j => letter w.E j i)
def increment := Carry.incTest a.Z a.U a.B

structure Perfect : Prop where
  shared : a.Shared
  circuit : ∀ p, a.localTest p
  addition : ∀ p, a.add p
  symbols : ∀ i p, a.outputAdd i p
  step : ∀ p, a.increment p

structure Small (e : ℝ) : Prop where
  shared : a.Shared
  circuit : Run.rate a.localTest ≤ e
  addition : Run.rate a.add ≤ e
  symbols : ∀ i, Run.rate (a.outputAdd i) ≤ e
  step : Run.rate a.increment ≤ e

theorem zero (h : a.Perfect) : a.Small 0 :=
  ⟨h.shared,(Run.zero_rate h.circuit).le,(Run.zero_rate h.addition).le,
    fun i => (Run.zero_rate (h.symbols i)).le,(Run.zero_rate h.step).le⟩

def tables : Tables w.L M :=
  ⟨Carry.unpack a.U,Carry.unpack a.B,Carry.unpack a.X,fun t => Carry.unpack (a.Z t),
    fun j => (a.D j).read⟩

theorem shared_iff : a.Shared ↔ a.tables.Shared w.E := by
  constructor
  · intro h
    exact ⟨fun j => congrArg Carry.unpack (h.unitScale j),
      fun j => congrArg Carry.unpack (h.code j),fun j => congrArg Carry.unpack (h.radix j),
      fun j i => congrArg Carry.unpack (h.position j i),
      fun j i => congrArg Carry.unpack (h.output j i)⟩
  · intro h
    exact ⟨fun j => Carry.unpack_injective (h.unitScale j),
      fun j => Carry.unpack_injective (h.code j),fun j => Carry.unpack_injective (h.radix j),
      fun j i => Carry.unpack_injective (h.position j i),
      fun j i => Carry.unpack_injective (h.output j i)⟩

theorem measured {e : ℝ} (h : a.Small e) : Measured w a.tables 1 1 e := by
  have hr : (𝔼 j, Run.rate (a.D j).accept) ≤ e := by
    simpa only [localTest,Run.rate,Run.mean_pair] using h.circuit
  refine ⟨a.shared_iff.mp h.shared,
    ⟨fun j _ => Run.rate (a.D j).accept,fun _ _ => Run.rate_nn _,fun _ => hr,
      fun j hj => (a.D j).measurements (hj 0) (by norm_num [tolerance])⟩,?_,?_,?_⟩
  · exact (Carry.add_rate a.Z a.B id).symm.trans_le h.addition
  · intro i
    exact (Carry.add_rate a.Z a.B _).symm.trans_le (h.symbols i)
  · exact (Carry.inc_rate a.Z a.U a.B).symm.trans_le h.step

theorem sound {e : ℝ} (h : a.Small e) (he : e ≤ threshold 1 1) : Halt w.E :=
  (a.measured h).sound he

/-- The program, common internal period, and all 19 input readings are
independent of the cyclic roots used by the test. -/
theorem perfect (w : Instance) (h : Halt w.E) {N : ℕ} (hN : 0 < N) :
    ∃ (M : ℕ) (_ : NeZero M) (a : Experiment w M), 1024 ∣ M ∧ N ∣ M ∧ a.Perfect := by
  obtain ⟨M,hM,d,T,hm,hn,hd,_,ht⟩ :=
    template.construct (actual w.E) (w.honest h) zero_lt_one hN
  choose D hdT _ hdA using template.realize ht
  let v := 1024*d
  let a : Experiment w M :=
    ⟨Carry.pack (Carry.honest M v), Carry.pack (Carry.honest M (w.L*v)),
     Carry.pack (Carry.honest M (v*w.E)),
     fun i => Carry.pack (Carry.honest M (Carry.values v i)), D⟩
  have he (j k) : a.tables.expose j k = Carry.honest M (v * actual w.E j k) := by
    change ((D j).read (.old (template.input k))).W.f = _
    rw [hdT]
    exact template.honest_input ht j k
  have hs : a.Shared := by
    apply a.shared_iff.mpr
    constructor
    · intro j
      change ((D j).read .scale).W.f = Carry.unpack (Carry.pack (Carry.honest M v))
      rw [hdT,Carry.unpack_honest]
      exact template.honest_scale ht j
    · intro j
      rw [he]
      exact (Carry.unpack_honest M (v*w.E)).symm
    · intro j
      rw [he,show actual w.E j 1 = w.L from rfl,mul_comm v]
      exact (Carry.unpack_honest M (w.L*v)).symm
    · intro j i
      rw [he,actual_pos]
      exact (Carry.unpack_honest _ _).symm
    · intro j i
      rw [he,actual_sym]
      exact (Carry.unpack_honest _ _).symm
  have hu := Carry.honest_pointwise M v (id : ZMod w.L → ZMod w.L)
  exact ⟨M,hM,a,hm,hn,hs,fun p => hdA p.1 p.2,hu.1,
    fun i => (Carry.honest_pointwise M v (fun j => letter w.E j i)).1,hu.2⟩

theorem characterization {A : Word → Prop} (h : REPred A) :
    ∃ (f : Word → Instance) (C : ℝ), 0 < C ∧ Transducer.LinearInput f ∧
      (∀ x, 2 ≤ x.length → (Address.count (f x).m : ℝ) ≤ C * scale x.length) ∧
      (∀ x, A x → ∀ N, 0 < N → ∃ (M : ℕ) (_ : NeZero M) (a : Experiment (f x) M),
        1024 ∣ M ∧ N ∣ M ∧ a.Perfect) ∧
      (∀ x, ¬ A x → ∀ (M : ℕ) [NeZero M] (a : Experiment (f x) M), ¬ a.Small (threshold 1 1)) := by
  obtain ⟨f,hm,_,_,_,hh,C,hC,hc⟩ := Transducer.language_linear h
  exact ⟨f,C,hC,hm,hc,fun x hx _ hn => perfect _ ((hh x).mp hx) hn,
    fun x hx _ _ a ha => hx ((hh x).mpr (a.sound ha le_rfl))⟩

end Experiment
end PZK.Input
