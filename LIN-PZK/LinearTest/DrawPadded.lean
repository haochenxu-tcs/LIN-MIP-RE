import LinearTest.DrawPlan

/-! # Extra parameter bits and auxiliary labels for the structural sampler
The new arithmetic tests ignore the extra fair bits. For every period
and every table, the complete arithmetic failure law stays unchanged. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity ChartsRecovery
open scoped Classical BigOperators

variable {r k : ℕ} {O : Type} (t : ℕ) (H : Type) [Fintype H] (P : Plan r k O)

def discard (a : Parameters P.m (P.t + t)) : Parameters P.m P.t :=
  (a.1,a.2.1,(divide P.t t a.2.2).1)

def padded : Plan r k O where
  m := P.m
  t := P.t + t
  pos := P.pos
  E := P.E
  J := P.J
  H := H
  ty := P.ty
  step a := P.step (discard t P a)
  site a := P.site (discard t P a)
  key a := P.key (discard t P a)
  accept a := P.accept (discard t P a)

theorem padded_fixed {F : Finset (Fin r → ℤ)} (h : P.Fixed F) : (padded t H P).Fixed F :=
  fun a => h (discard t P a)

theorem padded_address (a : Parameters P.m (P.t + t)) (i : Fin k) :
    (padded t H P).addressAt a i = P.addressAt (discard t P a) i := by
  rw [Plan.addressAt_eq,Plan.addressAt_eq]
  rfl

theorem discard_law (f : Parameters P.m P.t → ℝ) :
    (𝔼 a, f (discard t P a)) = 𝔼 b, f b := by
  have h (x y : Bits P.m) :
      (𝔼 z : Bits (P.t+t), f (x,y,(divide P.t t z).1)) = 𝔼 z, f (x,y,z) := by
    rw [divide_law (fun (z : Bits P.t) (_ : Bits t) => f (x,y,z))]
    simp only [Fintype.expect_const]
  simp only [← univ_product_univ,expect_product,discard,h]

theorem padded_law (D : O → Shape r) {M : ℕ} [NeZero M]
    (f : Tape.Tables D (padded t H P).target M) :
    joint D (padded t H P).target M f = joint D P.target M f := by
  unfold joint torusLoss
  refine Eq.trans ?_ (discard_law t P _)
  apply expect_congr rfl
  intro a _
  apply congrArg ChartsRecovery.rate
  funext x
  dsimp only [Plan.target]
  apply congrArg (fun b => P.accept (discard t P a) b = true)
  funext i
  rw [padded_address]
  rfl

end LinearTest.Draw
