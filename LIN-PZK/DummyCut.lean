import DummyMiss
import DummyAddressGuard
import DummyWalk

/-! A single cut budget valid for every sampled address and ground direction. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace PZK.DummyAddress
open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open Expand.Stage BitGame.ExternalPorts
open scoped Classical Topology BigOperators Matrix
attribute [local irreducible] System.time System.span
attribute [local instance high] LinearTest.Path.Network.pointDecEq
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme (k:=k) σ P C B S η)


variable (L : Labels M)

/-- The maximum is taken over all addresses at each stage. Only the fixed
set of guard words, indexed by J and Ground r, enters the trace estimate. -/
theorem cuts (hcol : Scheme.ColorStationaryInternal σ P C B S)
    (hgap : Guarded M) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hfee : ∀ n z, fee M L n z ≤ e n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n (z : Addr M n) (t : Ground r),
      (∑ j, (M.D n).wgt j * (𝔼 x, Framing.guardMiss (M.action n j) (M.transport n j)
        (L n j) z (guardWord (σ z.1) t) x)) ≤ ε n := by
  rcases isEmpty_or_nonempty (J × Ground r) with h|⟨j,t⟩
  · exact ⟨fun _ => 0,tendsto_const_nhds,fun n z t => (h.false (z.1,t)).elim⟩
  obtain ⟨b,hb,hgap⟩ := hgap
  let W (a : J × Ground r) := guardWord (σ a.1) a.2
  let T (n : ℕ) := ∑ a, trace M n (W a)
  have ht : Tendsto T atTop (𝓝 0) := by
    have h (a : J × Ground r) : Tendsto (fun n => trace M n (W a)) atTop (𝓝 0) :=
      M.trace_limitInternal hcol (W a)
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun a _ => h a)
  let f (n : ℕ) (a : Addr M n × Ground r) := cost M L n a.1 (W (a.1.1,a.2))
  choose a _ ha using fun n => exists_max_image univ (f n)
    (show (univ : Finset (Addr M n × Ground r)).Nonempty from ⟨((j,none),t),mem_univ _⟩)
  refine ⟨fun n => f n (a n),?_,fun n z t => ha n (z,t) (mem_univ _)⟩
  have hab : Tendsto (fun n => 2304*b n) atTop (𝓝 0) := by simpa using hb.const_mul 2304
  refine Framing.guard_squeeze _ e _ T 1 1 zero_le_one zero_le_one
    (fun n => cost_nn M L _ _ _) he hab ht ?_
  intro u hu
  have hall : ∀ᶠ n in atTop, ∀ a : J × Ground r, ∀ z : Addr M n,
      cost M L n z (W a) ≤ 2*u + 6*fee M L n z +
        2*(2304*Framing.gap (Framing.motion (S (M.φ n)) (W a)) (move M n z)) +
        trace M n (W a) :=
    eventually_all.mpr fun a => cost_bound M L (W a) hu
  filter_upwards [hall] with n hn
  let z := (a n).1
  let c := (z.1,(a n).2)
  have htr : trace M n (W c) ≤ T n := single_le_sum
    (f:=fun x => trace M n (W x)) (fun _ _ => trace_nn _ _ _) (mem_univ c)
  simp only [one_mul,mul_one]
  exact (hn c z).trans (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hfee n z) (by norm_num)))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hgap n z (a n).2) (by norm_num)) (by norm_num))) htr)

end PZK.DummyAddress
