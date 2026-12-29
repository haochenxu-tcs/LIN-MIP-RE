import LinearTest.DrawCommon

/-! P §5. Right transport of frames. The defect on a loop is measured on base
slots only, even if the automorphism groups grow along the sequence. -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ChartsRecovery BitGame.ExternalPorts Words ExpanderMass
open scoped BigOperators Classical
variable {X K B Γ : Type} [CommGroup B]

/-- Uniformly sample all coordinates. No choice of an invariant single frame is needed. -/
def allFrames (B : Type) [CommGroup B] [Fintype B] : Fintype (MulAut B) :=
  Fintype.ofInjective (fun s : MulAut B => (s : B → B)) (by
    intro s t h
    exact MulEquiv.ext (congrFun h))

attribute [local instance] allFrames

variable (Y : K → Perm X) (a : K → X → MulAut B)

/-- `a k x` sends the group at x to the group at Y k x. A frame
s sends the group at x into standard coordinates. -/
def lift (k : K) : Perm (X × MulAut B) where
  toFun z := (Y k z.1, z.2 * (a k z.1)⁻¹)
  invFun z := ((Y k)⁻¹ z.1, z.2 * a k ((Y k)⁻¹ z.1))
  left_inv := by rintro ⟨x,s⟩; simp
  right_inv := by rintro ⟨x,s⟩; simp

def backLetter (t : K × Bool) (x : X) : MulAut B :=
  if t.2 then a t.1 ((Y t.1)⁻¹ x) else (a t.1 x)⁻¹

/-- Transport from the endpoint back to the source for the inverse-word
read convention. In particular the listed letters are read left to right. -/
def back : Test.W K → X → MulAut B
  | [], _ => 1
  | t::w, x => backLetter Y a t x * back w ((Atom.orient Y t)⁻¹ x)

theorem read_lift (w : Test.W K) (x : X) (s : MulAut B) :
    read (lift Y a) w (x,s) = (read Y w x, s * back Y a w x) := by
  induction w generalizing s x with
  | nil => change (x,s) = (x,s * 1); rw [mul_one]
  | cons t w ih =>
    have h : (Atom.orient (lift Y a) t)⁻¹ (x,s) =
        ((Atom.orient Y t)⁻¹ x,s * backLetter Y a t x) := by
      rcases t with ⟨k,_|_⟩
      · simp only [Atom.orient, Bool.false_eq_true, if_false, inv_inv, backLetter]
        rfl
      · rfl
    simp only [ChartsRecovery.read,word,mul_inv_rev,Perm.mul_apply,back,h]
    exact (ih ((Atom.orient Y t)⁻¹ x) (s * backLetter Y a t x)).trans (by rw [mul_assoc]; rfl)

def broken (w : Test.W K) (x : X) : Prop :=
  read Y w x ≠ x ∨ back Y a w x ≠ 1

theorem bad_iff (w : Test.W K) (x : X) (s : MulAut B) :
    word (Atom.orient (lift Y a)) w (x,s) ≠ (x,s) ↔ broken Y a w x := by
  let W := word (Atom.orient (lift Y a)) w
  have h : W (x,s) = (x,s) ↔ read (lift Y a) w (x,s) = (x,s) := by
    change W (x,s) = (x,s) ↔ W⁻¹ (x,s) = (x,s)
    constructor
    · intro h
      exact (congrArg (fun z => W⁻¹ z) h).symm.trans (Perm.inv_apply_self W _)
    · intro h
      exact (congrArg W h).symm.trans (Perm.apply_inv_self W _)
  rw [ne_eq,h,read_lift,Prod.mk.injEq]
  have he : s * back Y a w x = s ↔ back Y a w x = 1 := by
    conv_lhs => rhs; rw [← mul_one s]
    exact mul_left_cancel_iff
  rw [he,not_and_or]
  rfl

theorem dens [Fintype X] (f : X → Prop) [DecidablePred f] :
    density {x | f x} = 𝔼 x, if f x then (1:ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card,density,points,sum_boole]
  congr 3
  ext
  simp

theorem avg_prod [Fintype X] {A : Type} [Fintype A] (f : X × A → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 s, f (x,s) := by
  rw [← univ_product_univ,expect_product]

theorem relCost_lift [Group Γ] [Fintype X] [Fintype B] {b : K → Γ} (w : Law b) :
    relCost w (lift Y a) = density {x | broken Y a w.val x} := by
  unfold relCost Hamming.d
  rw [dens,avg_prod,dens]
  simp only [Perm.one_apply,bad_iff,Fintype.expect_const]

end LinearTest.Framing
