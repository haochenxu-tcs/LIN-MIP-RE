import Recovery.MassFree

/-!
# Equivariant completion outside a prescribed subset
-/
noncomputable section
namespace LinearTest.PanelRepair.Free
open scoped Classical

variable {A H X : Type} [Group A] [Group H] (P : Free A X) {S : Set X}

def Stable (S : Set X) := ∀ a x, x ∈ S → P.act a x ∈ S

theorem Stable.complement {P : Free A X} (h : P.Stable S) : P.Stable Sᶜ := by
  intro a x hx hy
  exact hx (by simpa only [← P.mul,inv_mul_cancel,P.one] using h a⁻¹ _ hy)

def restrict (h : P.Stable S) : Free A (↥S) where
  act a x := ⟨P.act a x,h a x x.property⟩
  one x := Subtype.ext (P.one x)
  mul a b x := Subtype.ext (P.mul a b x)
  inj _ := fun _ _ he => P.inj _ (congrArg Subtype.val he)

section
variable (R : Free A (↥S)) (T : Free A (↥(Sᶜ : Set X)))

def piece (a : A) (x : X) : X :=
  if h : x ∈ S then (R.act a ⟨x,h⟩).val else (T.act a ⟨x,h⟩).val

theorem piece_in (a : A) (x : ↥S) : piece R T a x = (R.act a x).val := by
  rw [piece,dif_pos x.property]

theorem piece_out (a : A) (x : ↥(Sᶜ : Set X)) : piece R T a x = (T.act a x).val := by
  rw [piece,dif_neg x.property]

def splice : Free A X where
  act := piece R T
  one x := by
    by_cases h : x ∈ S
    · rw [piece,dif_pos h,R.one]
    · rw [piece,dif_neg h,T.one]
  mul a b x := by
    by_cases h : x ∈ S
    · rw [piece_in R T (a*b) ⟨x,h⟩,piece_in R T b ⟨x,h⟩,piece_in,R.mul]
    · rw [piece_out R T (a*b) ⟨x,h⟩,piece_out R T b ⟨x,h⟩,piece_out,T.mul]
  inj x := by
    intro a b he
    change piece R T a x = piece R T b x at he
    by_cases h : x ∈ S
    · rw [piece_in R T a ⟨x,h⟩,piece_in R T b ⟨x,h⟩] at he
      exact R.inj ⟨x,h⟩ (Subtype.ext he)
    · rw [piece_out R T a ⟨x,h⟩,piece_out R T b ⟨x,h⟩] at he
      exact T.inj ⟨x,h⟩ (Subtype.ext he)

end

def paste (e : Equiv.Perm (↥(Sᶜ : Set X))) (x : X) : X :=
  if h : x ∈ S then x else (e ⟨x,h⟩).val

theorem paste_out (e : Equiv.Perm (↥(Sᶜ : Set X))) (x : ↥(Sᶜ : Set X)) :
    paste e x = (e x).val := by
  rw [paste,dif_neg x.property]

theorem paste_inverse (e : Equiv.Perm (↥(Sᶜ : Set X))) :
    Function.LeftInverse (paste e.symm) (paste e) := by
  intro x
  by_cases h : x ∈ S
  · simp [paste,h]
  · rw [paste_out e ⟨x,h⟩,paste_out,e.symm_apply_apply]

def fixOn (e : Equiv.Perm (↥(Sᶜ : Set X))) : Equiv.Perm X where
  toFun := paste e
  invFun := paste e.symm
  left_inv := paste_inverse e
  right_inv := paste_inverse e.symm

variable [Fintype A] [Fintype X]

/-- Match two free actions without moving any point where all
translations already agree. -/
theorem matching (Q : Free A X) :
    ∃ e : Equiv.Perm X, (∀ a x, e (P.act a x) = Q.act a (e x)) ∧
      ∀ x, (∀ a, P.act a x = Q.act a x) → e x = x := by
  let B := {x | ∀ a, P.act a x = Q.act a x}
  have hp : P.Stable B := by
    intro a x hx b
    rw [← P.mul,hx (b*a),Q.mul,← hx a]
  have hq : Q.Stable B := by
    intro a x hx
    rw [← hx a]
    exact hp a _ hx
  obtain ⟨e,he⟩ := (P.restrict hp.complement).conjugate (Q.restrict hq.complement) rfl
  refine ⟨fixOn e,?_,?_⟩
  · intro a x
    change paste e (P.act a x) = Q.act a (paste e x)
    by_cases h : x ∈ B
    · rw [paste,dif_pos (hp a _ h),paste,dif_pos h,h a]
    · rw [paste,dif_neg (hp.complement a x h),paste,dif_neg h]
      exact congrArg Subtype.val (he a ⟨x,h⟩)
  · intro x hx
    exact dif_pos (show x ∈ B from hx)

theorem extend [Fintype H] (hd : Fintype.card (A × H) ∣ Fintype.card X)
    (h : P.Stable S) (R : Free (A × H) (↥S))
    (hr : ∀ a x, (R.act (a,1) x).val = P.act a x.val) :
    ∃ T : Free (A × H) X, (∀ a x, T.act (a,1) x = P.act a x) ∧
      ∀ u (x : ↥S), T.act u x = (R.act u x).val := by
  have hd' : Fintype.card (A × H) ∣ Fintype.card (↥(Sᶜ : Set X)) := by
    rw [Fintype.card_compl_set]
    exact Nat.dvd_sub hd R.divides
  obtain ⟨U,hU⟩ := (P.restrict h.complement).add_factor hd'
  refine ⟨splice R U,?_,piece_in R U⟩
  intro a x
  by_cases hx : x ∈ S
  · exact (piece_in R U _ ⟨x,hx⟩).trans (hr a _)
  · exact (piece_out R U _ ⟨x,hx⟩).trans (congrArg Subtype.val (hU a _))

end LinearTest.PanelRepair.Free
