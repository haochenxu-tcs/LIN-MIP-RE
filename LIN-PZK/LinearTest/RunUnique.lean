import LinearTest.RunExact

/-! # Excluding ties in the reported carries of perfect grid tests
The sum (or step) comparison at t=0 and t=1 and three derivatives
show that the reported real carry is within 50 mesh steps of an integer.
Thus the choice of nearest integer in exact witnesses is immaterial.
-/
noncomputable section
namespace LinearTest.Run
open GateFit
open Coefficient (Near delta)

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem unique_round {x y z : ZMod M → ℝ} {a b c : ℝ}
    (hs : ∀ t, Near (10*delta) (z t - x t - y t))
    (hx : Near (10*delta) (x (0+1) - x 0 - a))
    (hy : Near (10*delta) (y (0+1) - y 0 - b))
    (hz : Near (10*delta) (z (0+1) - z 0 - c))
    {i j : ℤ} (hi : Carry.Rounded (a+b-c) i) (hj : Carry.Rounded (a+b-c) j) : i = j := by
  obtain ⟨k₀,h₀⟩ := hs 0
  obtain ⟨k₁,h₁⟩ := hs (0+1)
  obtain ⟨l,hl⟩ := hx
  obtain ⟨m,hm⟩ := hy
  obtain ⟨n,hn⟩ := hz
  have he : |a+b-c - ((k₀-k₁-l-m+n : ℤ):ℝ)| < 1/2 := by
    have hd : 50*delta < 1/2 := by norm_num [delta_eq,base]
    rw [abs_lt]
    push_cast
    obtain ⟨h₀,h₀'⟩ := abs_le.mp h₀
    obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
    obtain ⟨hl,hl'⟩ := abs_le.mp hl
    obtain ⟨hm,hm'⟩ := abs_le.mp hm
    obtain ⟨hn,hn'⟩ := abs_le.mp hn
    constructor <;> linarith
  exact (closest he hi).symm.trans (closest he hj)

theorem sum_unique {P : GateFit.Wire M} (h : WireTest 0 P) (p : Pair M)
    {i j : ℤ} (hi : Carry.Rounded (Valuation.sumCarry P.b p.1 p.2) i)
    (hj : Carry.Rounded (Valuation.sumCarry P.b p.1 p.2) j) : i = j :=
  unique_round (x := (P.B.x p.1).f) (y := (P.B.y p.2).f) (z := (P.B.s (p.1+p.2)).f)
    (a := P.b.x p.1) (b := P.b.y p.2) (c := P.b.s (p.1+p.2))
    (fun t => z2 h.sum p t) (z2 h.X.derivative p.1 0) (z2 h.Y.derivative p.2 0)
    (z2 h.S.derivative _ 0) hi hj

theorem step_unique {P : GateFit.Wire M} (h : WireTest 0 P) (n : ZMod M)
    {i j : ℤ} (hi : Carry.Rounded (Valuation.stepCarry P.b P.a n) i)
    (hj : Carry.Rounded (Valuation.stepCarry P.b P.a n) j) : i = j :=
  unique_round (x := (P.B.x n).f) (y := P.W.f) (z := (P.B.x (n+1)).f)
    (a := P.b.x n) (b := P.a) (c := P.b.x (n+1))
    (fun t => z2 h.step n t) (z2 h.X.derivative n 0) (z1 h.derivative 0)
    (z2 h.X.derivative _ 0) hi hj

theorem reports_eq {P R : Register M} {B : Valuation.Reports M}
    (hp : WireTest 0 P.read) (hr : WireTest 0 R.read)
    (hb : Carry.Rounding B P.read.b R.read.b P.read.a R.read.a) :
    B = reports P R := by
  have hw := rounding P R
  have hs : B.sum = (reports P R).sum := funext fun p =>
    Prod.ext (sum_unique hp p (hb.sumLeft p) (hw.sumLeft p))
      (sum_unique hr p (hb.sumRight p) (hw.sumRight p))
  have ht : B.step = (reports P R).step := funext fun n =>
    Prod.ext (step_unique hp n (hb.stepLeft n) (hw.stepLeft n))
      (step_unique hr n (hb.stepRight n) (hw.stepRight n))
  cases B
  exact congrArg₂ Valuation.Reports.mk hs ht

end LinearTest.Run
