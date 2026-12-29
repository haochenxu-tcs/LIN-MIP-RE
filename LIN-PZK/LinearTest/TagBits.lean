import LinearTest.TagReduction

/-!
# Simultaneous signed permutation representation of all bit tags (P §1.2)

An element of the direct product acts on one row per bit. The space of
functions on all rows and the point set is the coefficient module.
-/
noncomputable section
namespace LinearTest.Tag.Bits
open Equiv SemidirectProduct LinearTest.Character

variable {I F X D R : Type} [Group F] [Ring R] [Fintype D] [DecidableEq D]

abbrev Sample (F D X I : Type) := X × (I → Row 2 F D)
abbrev Copies (R D I : Type) [Ring R] [Fintype D] [DecidableEq D] := I → Block R D

def actionPi (i : F →* R) : F →* MulAut (Copies R D I) where
  toFun g := {
    toFun t j := Block.action i g (t j)
    invFun t j := (Block.action i g).symm (t j)
    left_inv t := by funext j; simp
    right_inv t := by funext j; simp
    map_mul' a b := by funext j; simp }
  map_one' := by ext1 t; funext j; rw [map_one]; rfl
  map_mul' g h := by ext1 t; funext j; rw [map_mul]; rfl

abbrev All (i : F →* R) (D I : Type) [Fintype D] [DecidableEq D] :=
  SemidirectProduct (Copies R D I) F (actionPi i)

abbrev Chart (F D I : Type) [Group F] [Fintype D] [DecidableEq D] := All (letter 2 F) D I

variable (K : Type) [Field K]
def parity (a : ZMod 2) : K := if a = 0 then 1 else -1

theorem parity_add (a b : ZMod 2) : parity K (a + b) = parity K a * parity K b := by
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [parity,show (1 : ZMod 2) + 1 = 0 by decide]

def digit (b : Bool) : ZMod 2 := if b then 1 else 0
theorem parity_digit (b : Bool) : parity K (digit b) = sign K b := by
  cases b <;> simp [parity,digit,sign]

variable (ρ : F →* Perm X) (b : I → X → Bool)

def move (t : Copies (RingOf 2 F) D I) (x : Sample F D X I) : Sample F D X I :=
  (x.1,fun j => (t j).move (x.2 j))

theorem move_one (x : Sample F D X I) : move 1 x = x := by
  simp [move,Block.move_one]

theorem move_mul (t v : Copies (RingOf 2 F) D I) (x : Sample F D X I) :
    move (t * v) x = move v (move t x) := by
  simp [move,Block.move_mul]

variable [Fintype I]

def exponent (t : Copies (RingOf 2 F) D I) (x : Sample F D X I) : ZMod 2 :=
  ∑ j, functional ρ (digit ∘ b j) x.1 ((t j).increment (x.2 j))

theorem exponent_one (x : Sample F D X I) : exponent ρ b 1 x = 0 := by
  simp [exponent,Block.increment_one]

theorem exponent_mul (t v : Copies (RingOf 2 F) D I) (x : Sample F D X I) :
    exponent ρ b (t*v) x = exponent ρ b t x + exponent ρ b v (move t x) := by
  simp [exponent,Block.increment_mul, Finset.sum_add_distrib, move]

def signed : Copies (RingOf 2 F) D I →* Module.End K (Sample F D X I → K) where
  toFun t := {
    toFun v x := parity K (exponent ρ b t x) * v (move t x)
    map_add' v w := by funext x; simp [mul_add]
    map_smul' c v := by funext x; simp [mul_left_comm] }
  map_one' := by
    ext v x
    change parity K (exponent ρ b 1 x) * v (move 1 x) = v x
    simp [move_one, exponent_one,parity]
  map_mul' := by
    intro t s
    ext v x
    change parity K (exponent ρ b (t*s) x) * v (move (t*s) x) =
      parity K (exponent ρ b t x) * (parity K (exponent ρ b s (move t x)) *
        v (move s (move t x)))
    rw [exponent_mul,parity_add,move_mul,mul_assoc]

def outer : F →* Module.End K (Sample F D X I → K) where
  toFun g := {
    toFun v x := v (ρ g⁻¹ x.1,x.2)
    map_add' v w := rfl
    map_smul' c v := rfl }
  map_one' := by
    ext v x
    change v (ρ (1 : F)⁻¹ x.1,x.2) = v x
    rw [inv_one,map_one]
    rfl
  map_mul' := by
    intro g h
    ext v x
    change v (ρ (g*h)⁻¹ x.1,x.2) = v (ρ h⁻¹ (ρ g⁻¹ x.1),x.2)
    rw [mul_inv_rev,map_mul]
    rfl

theorem covariance (g : F) (t : Copies (RingOf 2 F) D I) :
    outer K ρ g * signed K ρ b t = signed K ρ b (actionPi (letter 2 F) g t) * outer K ρ g := by
  ext v x
  change parity K (exponent ρ b t (ρ g⁻¹ x.1,x.2)) * v (move t (ρ g⁻¹ x.1,x.2)) =
    parity K (exponent ρ b (fun j => Block.scale (letter 2 F g⁻¹) (t j)) x) *
      v (move t (ρ g⁻¹ x.1,x.2))
  simp only [exponent,Block.increment_scale,functional_shift]

def rep : Chart F D I →* Module.End K (Sample F D X I → K) where
  toFun t := signed K ρ b t.left * outer K ρ t.right
  map_one' := by simp
  map_mul' := by
    intro t s
    simp only [mul_left,mul_right,map_mul]
    rw [mul_assoc,mul_assoc,← mul_assoc (outer K ρ t.right),covariance,mul_assoc]

theorem rep_inl (t : Copies (RingOf 2 F) D I) : rep K ρ b (inl t) = signed K ρ b t := by
  simp [rep]

theorem rep_inr (g : F) : rep K ρ b (inr g : Chart F D I) = outer K ρ g := by
  simp [rep]

theorem fixed (g : F) : rep K ρ b (inr g : Chart F D I) (fun _ => 1) = fun _ => 1 := by
  rw [rep_inr]
  rfl


variable [DecidableEq I]

def z (j : I) : Copies (RingOf 2 F) D I := Pi.mulSingle j (Block.center 1)

omit [Fintype I] in
theorem move_z (j : I) (x : Sample F D X I) : move (z j) x = x := by
  apply Prod.ext
  · rfl
  · funext k
    by_cases h : k = j <;> simp [move,z,h,Block.move_one, Block.move_center]

theorem exponent_z (j : I) (x : Sample F D X I) : exponent ρ b (z j) x = digit (b j x.1) := by
  unfold exponent
  rw [Finset.sum_eq_single j]
  · simp [z, Block.increment_center,functional_one]
  · intro k _ hk
    simp [z,hk,Block.increment_one]
  · simp

theorem signed_z (j : I) (v : Sample F D X I → K) (x : Sample F D X I) :
    signed K ρ b (z j) v x = sign K (b j x.1) * v x := by
  change parity K (exponent ρ b (z j) x) * v (move (z j) x) = _
  rw [exponent_z,parity_digit,move_z]

def port (g : F) (j : I) : Chart F D I :=
  inr g * inl (z j) * inr g⁻¹

theorem translated (g : F) (j : I) (v : Sample F D X I → K) (x : Sample F D X I) :
    rep K ρ b (port g j) v x = sign K (b j (ρ g⁻¹ x.1)) * v x := by
  rw [port,map_mul,map_mul,rep_inr,rep_inr,rep_inl,Module.End.mul_apply,Module.End.mul_apply]
  change signed K ρ b (z j) (outer K ρ g⁻¹ v) (ρ g⁻¹ x.1,x.2) = _
  rw [signed_z]
  change sign K (b j (ρ g⁻¹ x.1)) * v (ρ (g⁻¹)⁻¹ (ρ g⁻¹ x.1),x.2) = _
  rw [inv_inv,map_inv,Perm.apply_inv_self]

theorem forbidden (q : List (F × I × Bool))
    (hx : ∀ x : X, ∃ a ∈ q, a.2.2 ≠ b a.2.1 (ρ a.1⁻¹ x)) :
    mask (rep K ρ b) (q.map fun a => (port (D := D) a.1 a.2.1,a.2.2)) = 0 := by
  ext v x
  simp only [LinearMap.zero_apply,Pi.zero_apply]
  specialize hx x.1
  induction q generalizing v with
  | nil => simp at hx
  | cons a q ih =>
    simp only [List.map_cons,mask_cons,Pi.smul_apply,Pi.add_apply,smul_eq_mul,translated]
    obtain ⟨c,hc,hbad⟩ := hx
    rcases List.mem_cons.mp hc with h | h
    · subst c
      rw [Affine.cancel_sign K _ _ hbad, mul_zero]
    · rw [ih v ⟨c,h,hbad⟩]
      simp

end LinearTest.Tag.Bits
