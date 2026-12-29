import DummyAddress
import Advance.PathDirectLimit

/-!
# From an external address to a single internally translated position

A port consists of a bit name, an external letter and an internal offset.
The shift bound only incurs a trace cost for the fixed internal offset set.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace PZK.DummyAddress

open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open Expand.Stage BitGame.ExternalPorts
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η) (L : Labels M)

def shifted (n : ℕ) (b : Addr M n) (d : Fin r → ℤ) :=
  (Framing.motion (S (M.φ n)) (Draw.translate d))⁻¹ * move M n b *
    Framing.motion (S (M.φ n)) (Draw.translate d)

def positionCost (n : ℕ) (j : Packet.Sorts (M.D n).K) (b : Addr M n)
    (d : Fin r → ℤ) (x : (M.D n).cnt j) : ℝ :=
  (Framing.native ((M.D n).part j x) (shifted M n b d)
    (Framing.back (M.action n j) (M.transport n j) (Draw.translate d) x
      (L n j b (ChartsRecovery.read (M.action n j) (Draw.translate d) x))) : ℝ) /
    ((M.D n).part j x).size

theorem position_one (n : ℕ) (b : Addr M n) (d : Fin r → ℤ) :
    (∑ j, (M.D n).wgt j * (𝔼 x, positionCost M L n j b d x)) ≤ 1 := by
  calc
    _ ≤ ∑ j, (M.D n).wgt j * 1 := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ((M.valid M.wired.some n).nn j)
      haveI := (M.D n).live j
      exact expect_le univ_nonempty fun x _ =>
        BitGame.native_le_one ((M.D n).part j x) _ _ (M.models n j x).size
    _ = 1 := by simpa using (M.D n).sum

variable {F : Finset (Fin r → ℤ)}

theorem position_bound (n : ℕ) (j : Packet.Sorts (M.D n).K)
    {t : ℝ} (ht : 0 < t) (hs : M.TracedSites F n t) (b : Addr M n)
    (d : Fin r → ℤ) (hd : d ∈ F) (x : (M.D n).cnt j) :
    positionCost M L n j b d x ≤
      (if ¬M.queryTrace n j d x then (1:ℝ) else 0) +
      (t + rate n + rate n) +
      2 * site M L n j b (ChartsRecovery.read (M.action n j) (Draw.translate d) x) := by
  let w := Draw.translate d
  let y := ChartsRecovery.read (M.action n j) w x
  let u := Framing.back (M.action n j) (M.transport n j) w x
  let e := Function.Embedding.subtype (· ∈ y.1.val.val.val)
  have hx := M.models n j x
  by_cases h : M.queryTrace n j d x
  · rw [if_neg (not_not.mpr h),zero_add]
    have ha := hs d hd (M.action n j) (fun x => x.1.val.val) (M.basis n j) x h
    have hm : shifted M n b d =
        Path.execute (onControls σ P C B S) (Test.rename Sum.inl w) (M.φ n) * move M n b *
        (Path.execute (onControls σ P C B S) (Test.rename Sum.inl w) (M.φ n))⁻¹ := by
      rw [M.along_action n w, inv_inv]
      rfl
    exact Framing.occurrence_pass (u:=u) (U:=M.localMove n j y) hx (M.link_eq n j x)
      ((M.valid M.wired.some n).exp2 j) ha hm (L n j b y)
  · rw [if_pos h]
    exact Framing.occurrence_fail hx ht.le (by unfold FiniteImage.rate; positivity)
      (u (L n j b y)) (shifted M n b d) e (move M n b) (M.localMove n j y (L n j b y))

private theorem switch {q : Prop} {d d' : Decidable q} {x y z : ℝ}
    (h : x ≤ @ite ℝ q d 1 0 + y + 2*z) :
    x ≤ @ite ℝ q d' 1 0 + y + 2*z := by
  rw [Subsingleton.elim d' d]
  exact h

theorem ranked (n : ℕ) (j : Packet.Sorts (M.D n).K)
    {t : ℝ} (ht : 0 < t) (hs : M.TracedSites F n t) (b : Addr M n)
    (d : Fin r → ℤ) (hd : d ∈ F) :
    (𝔼 x, positionCost M L n j b d x) ≤
      (∑ i ∈ F, M.missedTrace n j i) + (t + rate n + rate n) +
      2 * (𝔼 x, site M L n j b x) := by
  haveI := (M.D n).live j
  exact Framing.shifted_cost (k:=1) (Ω:=Unit) F (fun i x => ¬M.queryTrace n j i x)
    (fun _ _ => d) (fun _ _ => ChartsRecovery.read (M.action n j) (Draw.translate d))
    (fun _ x _ => positionCost M L n j b d x) (fun _ x _ => site M L n j b x)
    (fun _ _ => hd) (fun _ x _ => switch (position_bound M L n j ht hs b d hd x)) () 0

theorem position_mean (n : ℕ) {t : ℝ} (ht : 0 < t) (hs : M.TracedSites F n t)
    (b : Addr M n) (d : Fin r → ℤ) (hd : d ∈ F) :
    (∑ j, (M.D n).wgt j * (𝔼 x, positionCost M L n j b d x)) ≤
      (∑ i ∈ F, M.traceMean n i) + (t + rate n + rate n) + 2 * fee M L n b := by
  have h := Framing.shifted_mixture (k:=1) (s:=t + rate n + rate n) (M.D n).wgt F
    (p:=fun j => 𝔼 x, positionCost M L n j b d x)
    (q:=fun j => 𝔼 x, site M L n j b x)
    (e:=M.missedTrace n) ((M.valid M.wired.some n).nn) (M.D n).sum
    (fun j => by simpa only [Nat.cast_one,one_mul] using ranked M L n j ht hs b d hd)
  simp only [Nat.cast_one,one_mul] at h
  exact h

end PZK.DummyAddress
