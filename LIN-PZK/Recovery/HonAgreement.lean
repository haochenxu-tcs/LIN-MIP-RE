import Recovery.HonCoreActions
import Recovery.HonPairLimits

/-! # Matching the three shared panel actions

The zero coefficient can have a nonidentity permutation before taking
the limit. The addition relation bounds its support. This also controls
the commutator used to name the zero central coordinate.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 210000
namespace LinearTest.Hon.Panel
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom
open scoped Classical Topology

section
variable {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
abbrev PermSeq (X : ℕ → Type) := ∀ i, Equiv.Perm (X i)
def Close (l : Filter ℕ) (u v : PermSeq X) :=
  Tendsto (fun i => Hamming.d (u i) (v i)) l (𝓝 0)

namespace Close
variable {u v a b : PermSeq X}

theorem refl (u : PermSeq X) : Close l u u := by
  simp only [Close,Hamming.invariant.self]
  exact tendsto_const_nhds

theorem symm (h : Close l u v) : Close l v u := by
  apply Tendsto.congr' _ h
  exact Eventually.of_forall fun _ => Hamming.invariant.symm _ _

theorem trans (h : Close l u v) (g : Close l v a) : Close l u a := by
  unfold Close at *
  exact squeeze_zero (fun _ => Hamming.invariant.nonneg _ _)
    (fun _ => Hamming.invariant.triangle _ _ _) (by simpa only [add_zero] using h.add g)

theorem mul (h : Close l u v) (g : Close l a b) :
    Close l (fun i => u i * a i) (fun i => v i * b i) := by
  unfold Close at *
  exact squeeze_zero (fun _ => Hamming.invariant.nonneg _ _)
    (fun _ => Hamming.invariant.mul _ _ _ _) (by simpa only [add_zero] using h.add g)

theorem inv (h : Close l u v) : Close l (fun i => (u i)⁻¹) (fun i => (v i)⁻¹) := by
  simpa only [Close,Hamming.invariant.inv] using h

theorem comm (h : Close l u v) (g : Close l a b) :
    Close l (fun i => bracket (u i) (a i)) (fun i => bracket (v i) (b i)) :=
  ((h.mul g).mul h.inv).mul g.inv

end Close
end

variable {r k p : ℕ} [Fact p.Prime] {O J U V : Type} [Fintype J] [Fintype U]
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup V] [Module (ZMod p) V]
    (A : System r k J (Coeff p U)) (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData (A.pad B) p}
    (S : ∀ i, (A.pad B i).Points p) {d : ℕ → ℝ}

def rootSeq (a : Three) (x : Coeff p U) : PermSeq (fun i => Pt (S i).dim) :=
  fun i => A.letters B S i (rootName a x)

def pairs (a : Three) (x : Coord p U) : PermSeq (fun i => Pt (S i).dim) :=
  fun i => A.runWord B S i (wordAt a x)

def HasZero (l : Filter ℕ) := ∀ a, Close l (rootSeq A B S a 0) (fun _ => 1)

theorem full_zero (D : U →ₗ[ZMod p] Lift.TwoRing r p J) (σ : J → Shape r)
    (P : Relators r J (Coeff p U)) (C : Lift.Laws D)
    {R : Plan.Presentation.MatrixData ((Lift.full D k σ P C).pad B) p}
    {S : ∀ i, ((Lift.full D k σ P C).pad B i).Points p}
    (hs : ((Lift.full D k σ P C).presentation B ℓ).Readout R l S d) :
    HasZero (Lift.full D k σ P C) B S l := by
  intro a
  apply (Lift.addition_limit D σ P C B ℓ hs a 0 0).congr'
  filter_upwards with i
  rw [add_zero]
  have he (u : Equiv.Perm (Pt (S i).dim)) : Hamming.d (u*u) u = Hamming.d u 1 := by
    simpa only [mul_one] using Hamming.invariant.left u u 1
  exact he _

variable (h : HasZero A B S l)
include h in
theorem drop_center (a : Three) (x y : Coeff p U) :
    Close l (pairs A B S a (x,y,0)) (fun i =>
      rootSeq A B S (BitGame.next a) y i * rootSeq A B S a x i) := by
  let F := rootSeq A B S
  have hc : Close l (fun i => bracket (F a (left a 0) i)
      (F (BitGame.next a) (right a 0) i)) (fun _ => 1) := by
    by_cases he : BitGame.next a = 0
    · simpa only [left,right,if_pos he,bracket,mul_one,inv_one,mul_inv_cancel]
        using (Close.refl (F a (0,1))).comm (h (BitGame.next a))
    · simpa only [left,right,if_neg he,bracket,one_mul,inv_one,mul_one,mul_inv_cancel]
        using (h a).comm (Close.refl (F (BitGame.next a) (0,1)))
  have ht := (Close.refl (fun i => F (BitGame.next a) y i * F a x i)).mul hc
  simpa only [pairs,System.runWord,wordAt,word,orient,if_true,Bool.false_eq_true,if_false,
    mul_one,F,rootSeq,bracket,mul_assoc] using ht

include h in
theorem fst_close (a : Three) (x : Coeff p U) :
    Close l (pairs A B S a (x,0,0)) (rootSeq A B S a x) := by
  apply (drop_center A B S h a x 0).trans
  simpa only [one_mul] using (h (BitGame.next a)).mul (Close.refl (rootSeq A B S a x))

include h in
theorem snd_close (a : Three) (y : Coeff p U) :
    Close l (pairs A B S a (0,y,0)) (rootSeq A B S (BitGame.next a) y) := by
  apply (drop_center A B S h a 0 y).trans
  simpa only [mul_one] using (Close.refl (rootSeq A B S (BitGame.next a) y)).mul (h a)

end LinearTest.Hon.Panel
