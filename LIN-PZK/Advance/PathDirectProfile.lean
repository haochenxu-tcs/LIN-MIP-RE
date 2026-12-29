import Recovery.FrFamily

/-! # Comparing finite profiles directly under frame changes -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ChartsRecovery BitGame BitGame.ExternalPorts Character
open scoped BigOperators Classical
attribute [local instance] allFrames

variable {B Ω X K J : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]

def unframe (s : MulAut B) (t : List (B × Bool)) :=
  t.map (fun z => (s.symm z.1,z.2))

theorem mask_turn (P : Patch Ω B p) (s : MulAut B) (t : List (B × Bool)) :
    mask (pull (ZMod p) (turn P s).τ) t P.g =
      mask (pull (ZMod p) P.τ) (unframe s t) P.g := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    rcases z with ⟨a,b⟩
    have he (d : B) (f : Fin P.size → ZMod p) :
        pull (ZMod p) (turn P s).τ d f = pull (ZMod p) P.τ (s.symm d) f := by
      funext x
      change f (P.τ (s.symm d⁻¹) x) = f (P.τ (s.symm d)⁻¹ x)
      rw [map_inv]
    rw [show unframe s ((a,b)::t) = (s.symm a,b)::unframe s t from rfl,
      mask_cons,mask_cons,ih,he]

theorem sig_turn (n : ℕ) (P : Patch Ω B p) (s : MulAut B) (t : List (B × Bool)) :
    sig n (turn P s) t ↔ sig n P (unframe s t) := by
  change (t.length ≤ n ∧ mask (pull (ZMod p) (turn P s).τ) t P.g = 0) ↔ _
  rw [mask_turn]
  simp only [sig,profile,unframe,List.length_map]

theorem sig_turn_iff (n : ℕ) (P Q : Patch Ω B p) (s : MulAut B) :
    sig n (turn P s) = sig n (turn Q s) ↔ sig n P = sig n Q := by
  constructor
  · intro h
    funext t
    apply propext
    have he : sig n (turn P s) (unframe s.symm t) ↔ sig n (turn Q s) (unframe s.symm t) := by rw [h]
    rw [sig_turn,sig_turn] at he
    have hr : unframe s (unframe s.symm t) = t := by
      simp [unframe,Function.comp_def]
    rwa [hr] at he
  · intro h
    funext t
    exact propext (by rw [sig_turn,sig_turn,h])

variable (n : ℕ) (D : X → Patch Ω B p) (Y : K → Perm X) (a : K → X → MulAut B)

def sameProfile (w : Test.W K) (x : X) : Prop :=
  sig n (turn (D (read Y w x)) (back Y a w x)) = sig n (D x)

theorem sameProfile_iff (w : Test.W K) (x : X) (s : MulAut B) :
    sig n (patches D (read (lift Y a) w (x,s))) = sig n (patches D (x,s)) ↔
      sameProfile n D Y a w x := by
  rw [read_lift]
  exact sig_turn_iff n (turn (D (read Y w x)) (back Y a w x)) (D x) s

def directMismatch (q : Probe K J) (x : X) : ℝ :=
  if ∀ i, sameProfile n D Y a (q.u i).1 x then 0 else 1

theorem mismatch_exact (q : Probe K J) (x : X) (s : MulAut B) :
    mismatch n (patches D) (lift Y a) q (x,s) = directMismatch n D Y a q x := by
  have he (i : Fin q.k) : target (lift Y a) q (x,s) i =
      read (lift Y a) (q.u i).1 (x,s) := rfl
  simp only [mismatch,directMismatch,he,sameProfile_iff]

theorem discrepancy_exact {A : Type} {r : A → ℕ} [Fintype B] [Fintype X]
    (D : X → Patch (Atom.Pt r) B p) (Y : K → Perm X) (a : K → X → MulAut B) (q : Probe K J) :
    discrepancy n (patches D) (lift Y a) q = 𝔼 x, directMismatch n D Y a q x := by
  rw [discrepancy,avg_prod]
  simp only [mismatch_exact,Fintype.expect_const]

end LinearTest.Framing
