import LinearTest.RunUnique

/-! # Exact measured wire and gate rows pass at each root -/
noncomputable section
namespace LinearTest.Run
open GateFit Coefficient
open Registers (Gate)

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem probe_of (T : Probe3 M) (t u : ZMod M)
    (h : Near (10*delta) (T.read.h (t+u) - T.read.f t - T.read.g u)) :
    probe3 T t u := by
  apply approx_of
  rw [real_sub,real_sub]
  exact h

omit [NeZero M] in
theorem diff_of (T : Probe3 M) (b : LiftBin) (t : ZMod M)
    (h : Near (10*delta) (T.read.f (t+1) - T.read.f t - real (lift b))) : diff T b t := by
  apply approx_of
  rw [real_sub,real_sub]
  exact h

theorem exact_triple (T : ZMod M → Probe3 M)
    (h : TripleTest 0 (fun n => (T n).read)) (n t u : ZMod M) :
    probe3 (T n) t u := by
  unfold TripleTest Probe.tripleFailure at h
  exact probe_of _ _ _ (z3 h n t u)

theorem exact_slice (T : ZMod M → Probe3 M) (b : ZMod M → LiftBin)
    (h : ChartTest 0 (fun n => (T n).read) (fun n => real (lift (b n)))) (n t u : ZMod M) :
    slice (T n) (b n) t u := by
  rw [slice,exact_triple T h.triple,diff_of _ _ _ (z2 h.derivative n t)]
  rfl

theorem exact_wire (P : Register M) (h : WireTest 0 P.read) (z : Root M M) : regTest P z := by
  rcases z with ⟨⟨n,m⟩,t,u⟩
  have hs := z2 h.sum (n,m) t
  have ht := z2 h.step n t
  simp only [regTest,allB,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true,and_true]
  refine ⟨probe_of _ _ _ (z2 h.triple t u),diff_of _ _ _ (z1 h.derivative t),small_of h.range,
    exact_slice P.B.x P.b.x h.X _ _ _,exact_slice P.B.y P.b.y h.Y _ _ _,
    exact_slice P.B.s P.b.s h.S _ _ _,?_,?_⟩
  · apply approx_of
    rw [real_sub,real_sub]
    exact hs
  · apply approx_of
    rw [real_sub,real_sub]
    exact ht

theorem exact_unit (P : Register M) (h : UnitTest 0 P.read) (z : Root M M) : unitTest P z := by
  have h₁ : unit (lift P.a) := unit_of ⟨h.lower,h.upper⟩
  have h₂ : pin (circ (P.W.f z.2.1)) := pin_of (z1 h.power z.2.1)
  rw [unitTest,h₁,h₂]
  rfl

theorem exact_mult (U I J H : Register M) (Q : Corr M)
    (h : ProductTest 0 U.read I.read J.read H.read (reports U I) (readCorr Q))
    (z : Root M M) : multTest U I J H Q z := by
  rcases z with ⟨⟨n,m⟩,t,u⟩
  simp only [multTest,allB,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true,and_true]
  refine ⟨exact_triple Q.x h.X _ _ _,exact_triple Q.y h.Y _ _ _,
    exact_triple Q.s h.S _ _ _,?_,?_,?_⟩
  · apply approx_of
    simp only [real_sub,real_add,real_mul,Int.cast_neg]
    exact z2 h.sum (n,m) t
  · apply approx_of
    simp only [real_sub,real_add,real_mul,Int.cast_neg]
    exact z2 h.step n t
  · apply angle_of (by norm_num)
    rw [real_sub,Int.cast_ofNat]
    exact z2 h.angle n t

end LinearTest.Run
