import Advance.PathDirectProfile

/-! # Direct guard penalties on unframed rank slots -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ChartsRecovery BitGame BitGame.ExternalPorts Character
open scoped BigOperators Classical
attribute [local instance] allFrames

variable {B Ω X K J : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]
    (n : ℕ) (D : X → Patch Ω B p) (Y : K → Perm X) (a : K → X → MulAut B)
    (lab : J → X → B) (b : J) (w : Test.W K)

def directGuard (x : X) : ℝ :=
  if sameProfile n D Y a w x ∧ back Y a w x (lab b (read Y w x)) = lab b x then 0 else 1

theorem directGuard_nn (x : X) : 0 ≤ directGuard n D Y a lab b w x := by
  unfold directGuard
  split <;> norm_num

theorem guard_bit (x : X) (s : MulAut B) (hs : sameProfile n D Y a w x)
    (hb : back Y a w x (lab b (read Y w x)) = lab b x) :
    table n (patches D) (name lab) b (read (lift Y a) w (x,s)) =
      table n (patches D) (name lab) b (x,s) := by
  have hu : name lab b (read (lift Y a) w (x,s)) = name lab b (x,s) := by
    rw [read_lift]
    change s (back Y a w x (lab b (read Y w x))) = s (lab b x)
    rw [hb]
  unfold table
  rw [(sameProfile_iff n D Y a w x s).mpr hs,hu]

theorem directGuard_bound (x : X) (s : MulAut B) :
    (if table n (patches D) (name lab) b (read (lift Y a) w (x,s)) ≠
       table n (patches D) (name lab) b (x,s) then (1:ℝ) else 0) ≤
      directGuard n D Y a lab b w x := by
  by_cases he : sameProfile n D Y a w x ∧ back Y a w x (lab b (read Y w x)) = lab b x
  · rw [guard_bit n D Y a lab b w x s he.1 he.2,if_neg (not_not.mpr rfl)]
    exact directGuard_nn .. 
  · rw [directGuard,if_neg he]
    split <;> norm_num

theorem directGuard_density [Fintype B] [Fintype X] :
    ExpanderMass.density {z | table n (patches D) (name lab) b (read (lift Y a) w z) ≠
      table n (patches D) (name lab) b z} ≤ 𝔼 x, directGuard n D Y a lab b w x := by
  rw [dens,avg_prod]
  refine expect_le_expect fun x _ => ?_
  rw [← Fintype.expect_const (ι := MulAut B) (directGuard n D Y a lab b w x)]
  exact expect_le_expect fun s _ => directGuard_bound n D Y a lab b w x s

section Geometry
open Draw Draw.Plan
variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S) (A : Connection G) (V : O → Shape r)

def directCuts : ℝ := weighted G.mass fun j =>
  𝔼 z : P.target.Ω, ∑ i : Fin (P.target.ar z), ∑ t : Ground r,
    𝔼 x, directGuard k (G.patch j) (G.perm j) (A j) (G.lab j) (P.target.name z i)
      (guardWord (V (P.target.ty (P.target.name z i))) t) x

theorem directCuts_bound {δ C : ℝ} (h : G.Valid δ C) :
    (extend G A).cutError V ≤ directCuts G A V := by
  unfold Geometry.cutError directCuts weighted
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.nn j)
  unfold cutMean
  refine expect_le_expect fun z _ => sum_le_sum fun i _ => ?_
  unfold Component.cuts
  refine sum_le_sum fun t _ => ?_
  exact directGuard_density k (G.patch j) (G.perm j) (A j) (G.lab j)
    (P.target.name z i) (guardWord (V (P.target.ty (P.target.name z i))) t)

end Geometry
end LinearTest.Framing
