import LinearTest.RunProbes

/-! # The Boolean register tests imply the measured circular estimates -/
noncomputable section
namespace LinearTest.Run
open Finset Probe GateFit Coefficient
open scoped BigOperators Classical

variable {M : ℕ} [NeZero M] {ξ : ℝ}

omit [NeZero M] in
theorem probe_ok {T : Probe3 M} {t u : ZMod M} (h : probe3 T t u) :
    Near (10*delta) (T.read.h (t+u) - T.read.f t - T.read.g u) := by
  unfold probe3 at h
  simpa only [real_sub] using approx_ok h

omit [NeZero M] in
theorem diff_ok {T : Probe3 M} {b : LiftBin} {t : ZMod M} (h : diff T b t) :
    Near (10*delta) (T.read.f (t+1) - T.read.f t - real (lift b)) := by
  unfold diff at h
  simpa only [real_sub] using approx_ok h

theorem and_bool {a b : Bool} (h : a && b) : a = true ∧ b = true := by
  simpa using h

variable {c : Root M M → Bool}

theorem chart_probe (h : rate c ≤ ξ) (v : Coord) (T : ZMod M → Probe3 M)
    (hp : ∀ z t u, c (z,t,u) → probe3 (T (coord v z)) t u) :
    TripleTest ξ (fun n => (T n).read) := by
  unfold TripleTest tripleFailure
  apply coordTest h v
  exact fun z t u he => probe_ok (hp z t u he)

theorem chart (h : rate c ≤ ξ) (v : Coord) (T : ZMod M → Probe3 M) (b : ZMod M → LiftBin)
    (hp : ∀ z t u, c (z,t,u) → slice (T (coord v z)) (b (coord v z)) t u) :
    ChartTest ξ (fun n => (T n).read) (fun n => real (lift (b n))) := by
  refine ⟨chart_probe h v T (fun z t u he => (and_bool (hp z t u he)).1),
    ?_,fun _ => lift_bound _⟩
  have he := coordTest h v (fun n t _ =>
    Near (10*delta) ((T n).read.f (t+1) - (T n).read.f t - real (lift (b n))))
    (fun z t u ht => diff_ok (and_bool (hp z t u ht)).2)
  simpa only [Fintype.expect_const] using he

theorem wire_ok (P : Register M) (h : rate (regTest P) ≤ ξ) (hs : ξ < 1) :
    WireTest ξ P.read := by
  constructor
  · apply twoTest h
    intro z t u he
    exact probe_ok (allB_spec (b := probe3 P.W t u) he (by simp))
  · apply oneTest h
    intro z t u he
    exact diff_ok (allB_spec (b := diff P.W P.a t) he (by simp))
  · exact deterministic h hs fun z he =>
      small_ok (allB_spec (b := small (lift P.a)) he (by simp))
  · apply chart h .x P.B.x P.b.x
    intro z t u he
    exact allB_spec he (by simp [coord])
  · apply chart h .y P.B.y P.b.y
    intro z t u he
    exact allB_spec he (by simp [coord])
  · apply chart h .s P.B.s P.b.s
    intro z t u he
    exact allB_spec he (by simp [coord])
  · apply pairTest h
    intro z t u he
    have ha := allB_spec (b := approx (circ ((P.B.s (z.1+z.2)).f t) -
      circ ((P.B.x z.1).f t) - circ ((P.B.y z.2).f t))) he (by simp)
    simpa only [real_sub] using approx_ok ha
  · apply rowTest h
    intro n m t u he
    have ha := allB_spec (b := approx (circ ((P.B.x (n+1)).f t) -
      circ ((P.B.x n).f t) - circ (P.W.f t))) he (by simp)
    simpa only [real_sub] using approx_ok ha

theorem unit_ok' (P : Register M) (h : rate (unitTest P) ≤ ξ) (hs : ξ < 1) :
    UnitTest ξ P.read := by
  have ha : unit (lift P.a) := deterministic h hs (fun z he => (and_bool he).1)
  refine ⟨(unit_ok ha).1,(unit_ok ha).2,?_⟩
  apply oneTest h
  intro z t u he
  exact pin_ok (and_bool he).2

theorem mult_ok (U I J H : Register M) (Q : Corr M) (h : rate (multTest U I J H Q) ≤ ξ) :
    ProductTest ξ U.read I.read J.read H.read (reports U I) (readCorr Q) := by
  constructor
  · apply chart_probe h .x Q.x
    intro z t u he
    exact allB_spec he (by simp [coord])
  · apply chart_probe h .y Q.y
    intro z t u he
    exact allB_spec he (by simp [coord])
  · apply chart_probe h .s Q.s
    intro z t u he
    exact allB_spec he (by simp [coord])
  · exact rounding U I
  · apply pairTest h
    intro z t u he
    have ha := allB_spec (b := approx (circ ((Q.s (z.1+z.2)).f t) - circ ((Q.x z.1).f t) -
      circ ((Q.y z.2).f t) - (-sumCarry U z * circ (H.W.f t) + sumCarry I z * circ (J.W.f t))))
      he (by simp)
    simpa only [real_sub,real_add,real_mul,Int.cast_neg] using approx_ok ha
  · apply rowTest h
    intro n m t u he
    have ha := allB_spec (b := approx (circ ((Q.x (n+1)).f t) - circ ((Q.x n).f t) -
      (-stepCarry U n * circ (H.W.f t) + stepCarry I n * circ (J.W.f t)))) he (by simp)
    simpa only [real_sub,real_add,real_mul,Int.cast_neg] using approx_ok ha
  · apply rowTest h
    intro n m t u he
    have ha := allB_spec (b := angle 40 (circ ((Q.x n).f (t+1)) - circ ((Q.x n).f t))) he (by simp)
    simpa only [real_sub,Int.cast_ofNat] using angle_ok (by norm_num : (0:ℤ) < 40) ha

end LinearTest.Run
