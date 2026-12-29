import LinearTest.RunOffsets

/-! # All measured external tests from a uniform tuple (P F.1)
The selected external base is common to every comparison. Offsets and
internal probe arguments are still uniform at that base.
-/
noncomputable section
namespace LinearTest.Run
open Finset Probe
open scoped BigOperators
variable {L M : ℕ} [NeZero L] [NeZero M] (D : External L M)
    (d y : Probe3 M) (E : ℕ) {ξ : ℝ}

theorem measured_external (h : rate (offsetTest D d y E) ≤ ξ) :
    Nonempty (ExternalFit.Tests L E ξ d.read.f y.read.f) := by
  refine ⟨fun a => (D.F a).read.f,fun a => (D.F a).read.g,fun a => (D.F a).read.h,
    D.Z.read.f,D.Z.read.g,D.Z.read.h,offset D.B,offset_bound D.B,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold tripleFailure
    apply coordTest h .x
    intro z t u he
    exact probe_ok (allB_spec (b := probe3 (D.F z.1) t u) he (by simp))
  · apply twoTest h
    intro z t u he
    exact probe_ok (allB_spec (b := probe3 (D.F 0) t u) he (by simp))
  · apply twoTest h
    intro z t u he
    exact probe_ok (allB_spec (b := probe3 D.Z t u) he (by simp))
  · unfold ExternalFit.SumCheck
    apply pairTest h
    intro z t u he
    have ha := allB_spec (b := twist (mix D (z.1+z.2) t - mix D z.1 t - mix D z.2 t +
      wrap z.1 z.2 * circ (D.Z.f t))) he (by simp)
    simpa only [real_sub,real_add,real_mul,mix_real,wrap_cast] using twist_ok ha
  · unfold ExternalFit.ShiftCheck
    apply rowTest h
    intro a b t u he
    exact shift_ok D d 1 a t (allB_spec he (by simp))
  · unfold ExternalFit.ShiftCheck
    apply rowTest h
    intro a b t u he
    exact shift_ok D y E a t (allB_spec he (by simp))
  · unfold ExternalFit.RangeCheck
    apply rowTest h
    intro a b t u he
    have ha := allB_spec (b := angle 30 (mix D a (t+1) - mix D a t)) he (by simp)
    simpa only [real_sub,mix_real,Int.cast_ofNat] using angle_ok (by norm_num : (0:ℤ) < 30) ha

theorem choose_base (h : (𝔼 s, rate (offsetTest (D.atBase s) d y E)) ≤ ξ) :
    Nonempty (ExternalFit.Tests L E ξ d.read.f y.read.f) := by
  let f := fun s => rate (offsetTest (D.atBase s) d y E)
  obtain ⟨s,_,hs⟩ := exists_min_image univ f univ_nonempty
  have hh : (𝔼 _ : ZMod L, f s) ≤ 𝔼 z, f z := expect_le_expect hs
  rw [Fintype.expect_const] at hh
  exact measured_external (D.atBase s) d y E (hh.trans h)

end LinearTest.Run
