import LinearTest.DrawBits
import LinearTest.DrawLift
import LinearTest.TestPower

/-! # A concrete fair-tape block for P Appendix G.1
We keep a native name for every group element, including the identity.
The empty raw word is used as a tautology upon rejection.
The two fair selector bits give four branches of equal mass. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test
open scoped BigOperators Classical

variable {a b m : ℕ} {I : Type}

def divide (a b : ℕ) : Bits (a+b) ≃ Bits a × Bits b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def joinTests (u : Bits a → Bits b → Test I) (z : Bits (a+b)) : Test I :=
  u (divide a b z).1 (divide a b z).2

theorem join_mean (u : Bits a → Bits b → Test I) (f : W I → ℝ) :
    rawMean (joinTests u) f = 𝔼 x, 𝔼 y, rawValue f (u x y) := by
  refine (Fintype.expect_equiv (divide a b) _
    (fun p => rawValue f (u p.1 p.2)) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]

def flip (a : ℕ) : Bits (a+1) ≃ Bool × Bits a := (Fin.consEquiv (fun _ => Bool)).symm

def mix (u : Bits a → Test I) (v : Bits b → Test I) (z : Bits (a+b+1)) : Test I :=
  let p := flip (a+b) z
  if p.1 then u (divide a b p.2).1 else v (divide a b p.2).2

theorem mix_mean (u : Bits a → Test I) (v : Bits b → Test I) (f : W I → ℝ) :
    rawMean (mix u v) f = (rawMean u f + rawMean v f) / 2 := by
  let e := (flip (a+b)).trans (Equiv.prodCongr (Equiv.refl _) (divide a b))
  refine (Fintype.expect_equiv e _
    (fun p => rawValue f (if p.1 then u p.2.1 else v p.2.2)) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,Fintype.sum_bool,
      Fintype.card_bool]
  simp [← univ_product_univ,expect_product,rawMean]

theorem tape_term (f : Bits a → ℝ) (h : ∀ i, 0 ≤ f i) (i : Bits a) :
    f i ≤ 2^a * (𝔼 j, f j) := by
  have hl := single_le_sum (f := f) (fun j _ => h j) (mem_univ i)
  rwa [← Fintype.card_mul_expect,bit_card,Nat.cast_pow,Nat.cast_ofNat] at hl

def right (ext : GroupAt m → I) (h : GroupAt m) (z : Bits (9*m)) : Test I :=
  (draw z).elim (.raw []) (fun k => .raw (mulWord ext h k))

def both (ext : GroupAt m → I) (x y : Bits (9*m)) : Test I :=
  (draw x).elim (.raw []) (fun h => right ext h y)

def powers (ext : GroupAt m → I) (g : GroupAt m) (x : Bits m) :=
  right ext (g ^ (Flat.bitsEquiv m x).val)

def fixedGen (ext : GroupAt m → I) (s : Bits 4 → Gamma) (x : Bits 4) :=
  right ext (reduction m (s x))

def anchor (ext : GroupAt m → I) (name : Gamma → I) (s : Bits 4 → Gamma) (x : Bits 4) :
    Test I :=
  .raw (anchorWord (name (s x)) (ext (reduction m (s x))))

def length (m : ℕ) : ℕ := ((9*m + 9*m) + (m + 9*m) + 1) + ((4 + 9*m) + 4 + 1) + 1

theorem length_eq (m : ℕ) : length m = 37 * m + 11 := by unfold length;omega

def block (ext : GroupAt m → I) (name : Gamma → I) (s : Bits 4 → Gamma) (g : GroupAt m) :
    Bits (length m) → Test I :=
  mix (mix (joinTests (both ext)) (joinTests (powers ext g)))
      (mix (joinTests (fixedGen ext s)) (anchor ext name s))

theorem mix_all {p : Test I → Prop} {u : Bits a → Test I} {v : Bits b → Test I}
    (hu : ∀ x, p (u x)) (hv : ∀ y, p (v y)) (z : Bits (a+b+1)) : p (mix u v z) := by
  unfold mix
  dsimp only
  split
  · exact hu _
  · exact hv _

theorem join_all {p : Test I → Prop} {u : Bits a → Bits b → Test I}
    (hu : ∀ x y, p (u x y)) (z : Bits (a+b)) : p (joinTests u z) :=
  hu _ _

theorem block_bounded (ext : GroupAt m → I) (name : Gamma → I) (s : Bits 4 → Gamma)
    (g : GroupAt m) (n : ℕ) : ∀ z, Bounded n 3 (block ext name s g z) := by
  have hr (h : GroupAt m) (z : Bits (9*m)) : Bounded n 3 (right ext h z) := by
    unfold right
    cases draw z <;> simp [Bounded,mulWord]
  refine mix_all (mix_all (join_all ?_) (join_all (fun _ => hr _)))
    (mix_all (join_all (fun _ => hr _)) ?_)
  · intro x y
    unfold both
    cases draw x with
    | none => simp [Bounded]
    | some h => exact hr h y
  · intro x
    simp [anchor,Bounded,anchorWord]

end LinearTest.Draw
