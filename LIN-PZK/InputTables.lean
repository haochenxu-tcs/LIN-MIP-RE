import InputBinding
import CarryDigits
import CarryHonest
import TupleRead

/-!
## The arithmetic implication at a finite error threshold

Only first probes are required to coincide between different local
certificates. Inner registers and auxiliary wires may vary by position.
The global scale is read from one good certificate. Its nonvanishing
is a consequence of the circuit over the rationals.
-/
noncomputable section
namespace PZK.Input
open LinearTest AddressDigits Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

abbrev Wires (M : ℕ) [NeZero M] := template.Reg → GateFit.Wire M
variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Actual probes, including the shared scale, radix, program, and
L digit probes. No assignment of a numerical value is part of the data. -/
structure Tables (L M : ℕ) [NeZero L] [NeZero M] where
  U : ZMod M → ℝ
  B : ZMod M → ℝ
  X : ZMod M → ℝ
  Z : ZMod L → ZMod M → ℝ
  T : Fin (L^8) → Wires M

namespace Tables
variable (a : Tables L M) (E : ℕ) (ξ : ℝ)

def expose (j : Fin (L^8)) (k : Fin 19) := (a.T j (.old (template.input k))).W.f

structure Shared : Prop where
  unitScale : ∀ j, (a.T j .scale).W.f = a.U
  code : ∀ j, a.expose j 0 = a.X
  radix : ∀ j, a.expose j 1 = a.B
  position : ∀ j i, a.expose j (pos i) = a.Z (digit j i)
  output : ∀ j i, a.expose j (sym i) = a.Z (letter E j i)

def Good (j : Fin (L^8)) := template.Joint ξ (a.T j)
def value (f : ZMod M → ℝ) : ℝ := (Carry.read ξ f : ℝ)

theorem witness (h : a.Shared E) (j : Fin (L^8)) (g : a.Good ξ j) :
    value ξ a.U ≠ 0 ∧ Witness E (Carry.decoded ξ a.Z) (value ξ a.U) (value ξ a.B)
      (value ξ a.X) j := by
  obtain ⟨hne,x,hx,he⟩ := template.decode_read g
  rw [h.unitScale j] at hne he
  change ∀ k, value ξ (a.expose j k) = value ξ a.U * (x k : ℝ) at he
  refine ⟨hne,x,hx,?_,?_,?_,?_⟩
  · rw [← h.code j,he]
  · rw [← h.radix j,he]
  · intro i
    exact (congrArg (value ξ) (h.position j i).symm).trans (he _)
  · intro i
    exact (congrArg (value ξ) (h.output j i).symm).trans (he _)

private theorem some_good (hp : (𝔼 j, Carry.miss (a.Good ξ j)) ≤ 1/10000) :
    ∃ j, a.Good ξ j := by
  by_contra! h
  simp only [Carry.miss,if_neg (h _),Fintype.expect_const] at hp
  norm_num at hp

structure Accurate : Prop where
  shared : a.Shared E
  pos : 0 < ξ
  small : ξ ≤ 1 / 10^16
  local_error : (𝔼 j, Carry.miss (a.Good ξ j)) ≤ 1/10000
  uniform_add : Carry.addProbeError a.Z a.B id ≤ ξ/10000
  output_add : ∀ i, Carry.addProbeError a.Z a.B (fun j => letter E j i) ≤ ξ/10000
  increment : Carry.incProbeError a.Z a.U a.B ≤ ξ/10000

theorem sound (hL : 2 ≤ L) (hE : E < (L^8)^(L^8/2)) (h : a.Accurate E ξ) :
    Halt E ∧ value ξ a.U ≠ 0 ∧ value ξ a.B = L * value ξ a.U ∧
      value ξ a.X = value ξ a.U * E := by
  obtain ⟨j,hj⟩ := a.some_good ξ h.local_error
  have hs := ExternalFit.q_small h.small
  have fit (j) (g : a.Good ξ j) (k) :
      Carry.Fit ξ (a.expose j k) (value ξ (a.expose j k)) :=
    Carry.wire_read_fit (g.gates.wire _) hs
  have hu : Carry.Fit ξ a.U (value ξ a.U) := by
    rw [← h.shared.unitScale j]
    exact Carry.wire_read_fit (hj.gates.wire _) hs
  have hr : Carry.Fit ξ a.B (value ξ a.B) := by
    rw [← h.shared.radix j]
    exact fit j hj _
  have hp (k) (g : a.Good ξ k) (i) :
      Carry.Fit ξ (a.Z (digit k i)) (Carry.decoded ξ a.Z (digit k i)) := by
    have h' := fit k g (pos i)
    rw [h.shared.position] at h'
    exact h'
  have hy (k) (g : a.Good ξ k) (i) :
      Carry.Fit ξ (a.Z (letter E k i)) (Carry.decoded ξ a.Z (letter E k i)) := by
    have h' := fit k g (sym i)
    rw [h.shared.output] at h'
    exact h'
  obtain ⟨hD,hm⟩ := Carry.many_good a.Z a.U a.B _ _ (received L E) (a.Good ξ)
    hu hr h.pos hs h.local_error hp hy h.uniform_add h.output_add h.increment
  have hd := (a.witness E ξ h.shared j hj).1
  have hb := binding hL hE hd hD (fun k (g : a.Good ξ k) =>
    (a.witness E ξ h.shared k g).2) hm
  exact ⟨hb.1,hd,hD,hb.2⟩

/-- Every local test has a perfect grid, including the nested tests.
The carry terms vanish for arbitrary laws on the second address. -/
structure Exact : Prop where
  shared : a.Shared E
  honest : ∃ d : ℝ, 0 < d ∧ template.Honest d (actual E) a.T
  all_good : ∀ j, a.Good 0 j
  uniform_add : Carry.addProbeError a.Z a.B id = 0
  output_add : ∀ i, Carry.addProbeError a.Z a.B (fun j => letter E j i) = 0
  increment : Carry.incProbeError a.Z a.U a.B = 0

theorem complete (hL : 2 ≤ L) (hE : E < (L^8)^(L^8/2)) (h : Halt E)
    {N : ℕ} (hN : 0 < N) :
    ∃ (M : ℕ) (_ : NeZero M) (a : Tables L M), 1024 ∣ M ∧ N ∣ M ∧ a.Exact E := by
  obtain ⟨M,hM,d,T,hm,hn,hd,_,ht⟩ :=
    template.construct (actual E) (actual_R hL hE h) zero_lt_one hN
  let v := 1024*d
  let a : Tables L M :=
    ⟨Carry.honest M v,Carry.honest M (L*v),Carry.honest M (v*E),
      fun i => Carry.honest M (Carry.values v i), T⟩
  have he (j k) : a.expose j k = Carry.honest M (v * actual E j k) :=
    template.honest_input ht j k
  have hs : a.Shared E := by
    refine ⟨template.honest_scale ht, fun j => he j 0, ?_, ?_, ?_⟩
    · intro j
      rw [he,show actual E j 1 = L from rfl,mul_comm v]
    · intro j i
      rw [he,actual_pos]
      rfl
    · intro j i
      rw [he,actual_sym]
      rfl
  have ha := Carry.honest_tests M v (id : ZMod L → ZMod L)
  exact ⟨M,hM,a,hm,hn,hs,⟨d,hd,ht⟩,template.measured ht,ha.1,
    fun i => (Carry.honest_tests M v (fun j => letter E j i)).1,ha.2⟩

end Tables
end PZK.Input
