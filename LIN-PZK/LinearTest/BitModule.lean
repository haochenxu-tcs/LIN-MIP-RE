import LinearTest.TestDual
import LinearTest.TagBitReduction

/-!
# A six-copy honest action for the bit and root tests (P §2.2)

A bit tag acts on each copy by the same signed permutation. The three
cyclic elementary roots may use arbitrary linear entries on two copies.
For two entries in the same root the cross term vanishes exactly.
-/
noncomputable section
namespace LinearTest.BitGame
open Equiv SemidirectProduct Character

abbrev K (p : ℕ) := ZMod p
abbrev Three := Fin 3
abbrev Two := Fin 2
abbrev Tags (G J : Type) [Group G] := Tag.Bits.Original (ZMod 2) G Three J

variable {G X J : Type} [Group G] (p : ℕ) [Fact p.Prime] (ρ : G →* Perm X)

abbrev Base (ρ : G →* Perm X) (J : Type) := Tag.Bits.Sample ρ.range Three X J
abbrev Double (p : ℕ) (ρ : G →* Perm X) (J : Type) := Two → Base ρ J → K p
abbrev Space (p : ℕ) (ρ : G →* Perm X) (J : Type) := Three → Double p ρ J
abbrev Action (p : ℕ) [Fact p.Prime] (ρ : G →* Perm X) (J : Type) :=
  (Module.End (K p) (Space p ρ J))ˣ
abbrev Entry (p : ℕ) [Fact p.Prime] (ρ : G →* Perm X) (J : Type) :=
  Module.End (K p) (Double p ρ J)

def lin (J : Type) : Action p ρ J →* Module.End (K p) (Space p ρ J) := Units.coeHom _

def marked (J : Type) : Space p ρ J :=
  fun i j _ => if i = 0 ∧ j = 0 then 1 else 0

theorem marked_ne [Nonempty X] (J : Type) : marked p ρ J ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro h
  have hh := congrFun (congrFun (congrFun h 0) 0) (x,0)
  simp [marked] at hh

def next (i : Three) := i + 1

theorem next_ne (i : Three) : i ≠ next i := by fin_cases i <;> decide

def shear (i : Three) (T : Entry p ρ J) : Action p ρ J :=
  (Affine.root i (next i) (next_ne i) (AddMonoidHom.id (Entry p ρ J))).toHomUnits
    (Multiplicative.ofAdd T)

theorem shear_mul (i : Three) (T U : Entry p ρ J) :
    shear p ρ i T * shear p ρ i U = shear p ρ i (T+U) :=
  (map_mul _ (Multiplicative.ofAdd T) (Multiplicative.ofAdd U)).symm

theorem shear_diff (i : Three) (T U : Entry p ρ J) :
    (lin p ρ J (shear p ρ i T) - 1) * (lin p ρ J (shear p ρ i U) - 1) = 0 := by
  change (1 + Affine.block i (next i) T - 1) * (1 + Affine.block i (next i) U - 1) = 0
  rw [add_sub_cancel_left,add_sub_cancel_left,Affine.block_mul i (next i) (next_ne i)]

variable [Fintype J] (b : J → X → Bool)

def diag : Tags G J →* Module.End (K p) (Space p ρ J) where
  toFun s := {
    toFun w i j := Tag.Bits.realize (ZMod 2) (K p) ρ b s (w i j)
    map_add' := by intro w v; funext i j; simp
    map_smul' := by intro a w; funext i j; simp }
  map_one' := by ext w i j x; simp
  map_mul' := by intro s t; ext w i j x; simp

def act : Tags G J →* Action p ρ J := (diag p ρ b).toHomUnits

theorem fixed (g : G) : lin p ρ J (act p ρ b (inr g)) (marked p ρ J) = marked p ρ J := by
  funext i j
  change Tag.Bits.realize (ZMod 2) (K p) ρ b (inr g : Tags G J)
    (marked p ρ J i j) = marked p ρ J i j
  unfold marked
  by_cases h : i = 0 ∧ j = 0
  · simpa only [if_pos h] using Tag.Bits.realize_fixed (D := Three) (ZMod 2) (K p) ρ b g
  simp [h]
  exact map_zero _

theorem mask_copy (l : List (Tags G J × Bool)) (v : Space p ρ J) (i : Three) (j : Two) :
    mask (lin p ρ J) (l.map (Prod.map (act p ρ b) id)) v i j =
      mask (Tag.Bits.realize (ZMod 2) (K p) ρ b) l (v i j) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨s,c⟩
    rw [List.map_cons,Prod.map_apply,mask_cons,mask_cons]
    simp only [Pi.smul_apply,Pi.add_apply,id_eq]
    change _ • (_ + _ • Tag.Bits.realize (ZMod 2) (K p) ρ b s
      (mask (lin p ρ J) (l.map (Prod.map (act p ρ b) id)) v i j)) = _
    rw [ih]

variable [DecidableEq J]

def translated (g : G) (j : J) := act p ρ b (Tag.Bits.originalPort (ZMod 2) g j)

theorem forbidden (q : List (G × J × Bool))
    (hx : ∀ x : X, ∃ a ∈ q, a.2.2 ≠ b a.2.1 (ρ a.1⁻¹ x)) (v : Space p ρ J) :
    mask (lin p ρ J) (q.map fun a => (translated p ρ b a.1 a.2.1,a.2.2)) v = 0 := by
  let l : List (Tags G J × Bool) :=
    q.map fun a => (Tag.Bits.originalPort (ZMod 2) a.1 a.2.1,a.2.2)
  have hl : q.map (fun a => (translated p ρ b a.1 a.2.1,a.2.2)) =
      l.map (Prod.map (act p ρ b) id) := by rw [show l = _ from rfl,List.map_map]; rfl
  rw [hl]
  funext i j
  rw [mask_copy,show mask (Tag.Bits.realize (ZMod 2) (K p) ρ b) l = 0 from
    Tag.Bits.realize_forbidden (ZMod 2) (K p) ρ b q hx]
  rfl

end LinearTest.BitGame
