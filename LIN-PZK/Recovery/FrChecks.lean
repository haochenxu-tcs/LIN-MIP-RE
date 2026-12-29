import Recovery.FrMotion

/-! P §5. Guard checks are charged to native shifts and commutators.
Neither the predicate nor the chosen character occurs in these budgets. -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ChartsRecovery BitGame BitGame.ExternalPorts Character
open scoped BigOperators Classical
attribute [local instance] allFrames

variable {B Ω X K J M H E A : Type} [CommGroup B] [Fintype B] {p : ℕ} [Fact p.Prime]
    {δ : ℝ} (D : X → Patch Ω B p) (Y : K → Perm X) (a : K → X → MulAut B)
    (F : Links D) (V : Test.W K → Perm Ω) (lab : J → X → B) (R : J → Perm Ω)

structure Good (δ : ℝ) : Prop where
  size : ∀ x, 0 < (D x).size
  rel : ∀ x, δ * (D x).size ≤ (D x).d
  inv : ∀ x, Invariant (pull _ (D x).τ) (D x).code
  dist : ∀ x, Minimum (D x).code (D x).d
  code : ∀ x, (D x).g ∈ (D x).code

def across (w : Test.W K) (x : X) :=
  let y := read Y w x
  both (D x) (D y) (back Y a w x) (F x y) (F y x)

def hop (w : Test.W K) (x : X) (U : Perm Ω) (b : J) : ℕ :=
  let y := read Y w x
  moveCost (D x) (D y) (F x y) (F y x) (back Y a w x) (V w) U (R b) (lab b y)

/-- This penalty is sufficient for agreement of the port's two bits
in *every* frame. It is independent of the size of the frame group. -/
def charge (δ : ℝ) (n : ℕ) (b : J) (w : Test.W K) (x : X) : ℝ :=
  ((overlap (D x) + native (D x) (R b) (lab b x) +
    hop D Y a F V lab R w x (R b) b : ℕ) : ℝ) / (D x).size +
  2^n * across D Y a F w x / δ

theorem guard_bound (hδ : 0 < δ) (g : Good D δ) (n : ℕ) (b : J) (w : Test.W K)
    (x : X) (s : MulAut B) :
    let c := table n (patches D) (name lab) b
    (if c (read (lift Y a) w (x,s)) ≠ c (x,s) then (1:ℝ) else 0) ≤
      charge D Y a F V lab R δ n b w x := by
  dsimp only
  rw [read_lift]
  let y := read Y w x
  let u := back Y a w x
  have ha : 0 ≤ across D Y a F w x := both_nn ..
  let m := overlap (D x) + native (D x) (R b) (lab b x) + hop D Y a F V lab R w x (R b) b
  have hm : (0:ℝ) ≤ (m:ℝ) / (D x).size := by positivity
  have ht : 0 ≤ (2:ℝ)^n * across D Y a F w x / δ := by positivity
  split
  next hb =>
    by_contra! h
    have h₁ : (m:ℝ) / (D x).size < 1 := (le_add_of_nonneg_right ht).trans_lt h
    have h₂ : (2:ℝ)^n * across D Y a F w x / δ < 1 := (le_add_of_nonneg_left hm).trans_lt h
    rw [div_lt_iff₀ (by exact_mod_cast g.size x : (0:ℝ) < (D x).size),one_mul] at h₁
    rw [div_lt_iff₀ hδ,one_mul] at h₂
    have he : u (lab b y) = lab b x := by
      by_contra hn
      have hh : (D x).size ≤ m :=
        (separate (D x) (lab b x) (u (lab b y)) (R b) (Ne.symm hn)).trans
          (Nat.add_le_add_left (move_bound (D x) (D y) (F x y) (F y x) u (V w)
            (R b) (R b) (lab b y)) _)
      exact (not_le.mpr h₁) (by exact_mod_cast hh)
    exact hb (bit_agrees (D x) (D y) (F x y) s u (F y x)
      (g.size x) (g.rel x) (g.inv x) (g.dist x) (g.code x)
      (g.size y) (g.rel y) (g.inv y) (g.dist y) (g.code y) h₂ he)
  next =>
    exact add_nonneg hm ht

theorem guard_density [Fintype X] (hδ : 0 < δ) (g : Good D δ) (n : ℕ) (b : J) (w : Test.W K) :
    ExpanderMass.density {z | table n (patches D) (name lab) b (read (lift Y a) w z) ≠
      table n (patches D) (name lab) b z} ≤
      𝔼 x, charge D Y a F V lab R δ n b w x := by
  rw [dens,avg_prod]
  refine expect_le_expect fun x _ => ?_
  rw [← Fintype.expect_const (ι := MulAut B) (charge D Y a F V lab R δ n b w x)]
  exact expect_le_expect fun s _ => guard_bound D Y a F V lab R hδ g n b w x s

theorem path_lift (q : Probe K J) (x : X) (s : MulAut B) :
    pathError (patches D) (lift Y a) (links D F) q (x,s) =
      ∑ i, across D Y a F (q.u i).1 x := by
  unfold pathError
  refine sum_congr rfl fun i _ => ?_
  have h : target (lift Y a) q (x,s) i =
      (read Y (q.u i).1 x, s * back Y a (q.u i).1 x) := read_lift .. 
  rw [h]
  let z := read Y (q.u i).1 x
  let u := back Y a (q.u i).1 x
  change edgeError (turn (D x) s) (turn (turn (D z) u) s) (F x z) +
    edgeError (turn (turn (D z) u) s) (turn (D x) s) (F z x) = _
  rw [edge_turn, edge_turn]
  rfl

section AccessBound
variable {r : A → ℕ} (P : X → Patch (Atom.Pt r) B p) (F : Links P)
    (V : Test.W K → Perm (Atom.Pt r)) (L : J × H → X → B) (R : J × H → Perm (Atom.Pt r))
    (S : Name M J E → Perm (Atom.Pt r)) (q : Access M K J H)

def portCost (x : X) : ℝ :=
  ((univ.sup fun i : Fin q.native.k =>
    hop P Y a F V L R (q.internal i) x (shift S q.native.u i)
      ((q.native.u i).2,q.address i) : ℕ) : ℝ) / (P x).size

theorem transport_bound (x : X) (s : MulAut B) :
    transport (patches P) (lift Y a) (name L) S q (x,s) ≤ portCost Y a P F V L R S q x := by
  unfold ExternalPorts.transport portCost
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ (P x).size)
  apply Nat.cast_le.mpr
  unfold ExternalPorts.shiftCount
  apply Finset.sup_le
  intro i _
  refine le_trans ?_ (le_sup (s := univ) (f := fun i =>
    hop P Y a F V L R (q.internal i) x (shift S q.native.u i)
      ((q.native.u i).2,q.address i)) (mem_univ i))
  let w := q.internal i
  let y := read Y w x
  let u := back Y a w x
  let b := ((q.native.u i).2,q.address i)
  have h : target (lift Y a) (chart q) (x,s) i = (y,s*u) := read_lift ..
  unfold BitGame.labels
  rw [h]
  have hb : (turn (P x) s).τ ((name L b (y,s*u))⁻¹) = (P x).τ ((u (L b y))⁻¹) := by
    change (P x).τ (s.symm ((s (u (L b y)))⁻¹)) = _
    rw [map_inv,MulEquiv.symm_apply_apply]
  change ham (_ ∘ (P x).link)
      ((P x).link ∘ (turn (P x) s).τ ((name L b (y,s*u))⁻¹)) ≤ _
  rw [hb]
  exact move_bound (P x) (P y) (F x y) (F y x) u (V w) _ (R b) (L b y)

theorem access_bound [Fintype X] :
    displacement (patches P) (lift Y a) (name L) S q ≤
      𝔼 x, portCost Y a P F V L R S q x := by
  rw [ExternalPorts.displacement,avg_prod]
  refine expect_le_expect fun x _ => ?_
  rw [← Fintype.expect_const (ι := MulAut B) (portCost Y a P F V L R S q x)]
  exact expect_le_expect fun s _ => transport_bound Y a P F V L R S q x s

end AccessBound
end LinearTest.Framing
