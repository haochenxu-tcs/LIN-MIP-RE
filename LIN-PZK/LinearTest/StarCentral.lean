import LinearTest.StarDifference
import LinearTest.StarCertificate
import Mathlib.Tactic.Module

/-! # Central differences of mixed-star functions

At an arbitrary chamber x use the integer Heisenberg lattice through x
given by a vector v. Every lattice site is a permutation as x varies.
Thus the integer certificate is robust in normalized Hamming distance.
-/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {X Y : W V p → ZMod p}

def center (v : V) (x : W V p) : W V p := (x.1,x.2.1,x.2.2 + v)

omit [Fact p.Prime] [Module (ZMod p) V] in
theorem row_perm (v : V) : Function.Bijective (row v (p := p)) :=
  by exact Function.bijective_iff_has_inverse.mpr ⟨row (-v),fun x => by simp [row],fun x => by simp [row]⟩

omit [Fact p.Prime] [Module (ZMod p) V] in
theorem center_perm (v : V) : Function.Bijective (center v (p := p)) :=
  by exact Function.bijective_iff_has_inverse.mpr ⟨center (-v),fun x => by simp [center],fun x => by simp [center]⟩

theorem line_perm (b : ZMod p) : Function.Bijective (line b (V := V)) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨line (-b),fun x => ?_,fun x => ?_⟩ <;> simp [line]

def grid (v : V) (a b c : ℤ) (x : W V p) :=
  row (a • v) (center ((c+1) • v) (line (b : ZMod p) x))

theorem grid_perm (v : V) (a b c : ℤ) : Function.Bijective (grid (p := p) v a b c) :=
  (row_perm _).comp ((center_perm _).comp (line_perm _))

theorem grid_step (v : V) (a b c j : ℤ) (x : W V p) :
    line (j : ZMod p) (grid v a b c x) = grid v a (b+j) (c+j*a) x := by
  simp only [grid,row,line,center,Int.cast_add,Prod.mk.injEq]
  refine ⟨trivial,by abel,?_⟩
  rw [add_smul (b : ZMod p),smul_add,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
  module

omit [Module (ZMod p) V] in
theorem row_lattice (hX : Row X) (v : V) (x : W V p) (a : ℤ) :
    X (row (a • v) x) = X x + a * (X (row v x) - X x) := by
  let L : V →+ ZMod p :=
    { toFun := fun u => X (row u x) - X x
      map_zero' := by simp [row]
      map_add' := fun u w => by
        have h := hX w u x
        rw [show row w (row u x) = row (u+w) x by simp [row,add_assoc]] at h
        linear_combination h }
  have he := map_zsmul L a v
  rw [zsmul_eq_mul] at he
  exact (sub_eq_iff_eq_add'.mp he)

def curve (v : V) (b c : ℤ) (x : W V p) := center ((c+1) • v) (line (b : ZMod p) x)

theorem grid_zero (hp : 12 < p) (hX : Row X) (v : V) (x : W V p)
    (h : ∀ a b c : ℤ, -2 ≤ a → a ≤ 2 → -1 ≤ b → b ≤ 1 → -2 ≤ c → c ≤ 3 →
      delta (line (-1)) (delta (line 1) X) (grid v a b c x) = 0) :
    diff (center v) 3 X x = 0 := by
  let A (b c : ℤ) := X (curve v b c x)
  let B (b c : ℤ) := X (row v (curve v b c x)) - X (curve v b c x)
  have he (a b c : ℤ) : X (grid v a b c x) = A b c + a * B b c :=
    row_lattice hX v (curve v b c x) a
  have hc : 12 * (A 0 2 - 3 * A 0 1 + 3 * A 0 0 - A 0 (-1)) = 0 := by
    apply central_identity A B
    intro a b c ha ha' hb hb' hc hc'
    have hu := h a b c ha ha' hb hb' hc hc'
    have hn : line (V := V) (-1 : ZMod p) (grid v a b c x) = grid v a (b-1) (c-a) x := by
      simpa [sub_eq_add_neg] using grid_step v a b c (-1) x
    have hj : line (V := V) (1 : ZMod p) (grid v a b c x) = grid v a (b+1) (c+a) x := by
      simpa using grid_step v a b c 1 x
    unfold delta at hu
    rw [show line 1 (line (-1) (grid v a b c x)) = grid v a b c x by simp [line],hn,hj,
      he,he,he] at hu
    simp only [A,B] at hu ⊢
    linear_combination -hu
  have hs : (12 : ZMod p) ≠ 0 := by
    have hi := (ZMod.natCast_zmod_eq_zero_iff_dvd 12 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    norm_num at hi
    exact hi
  have hz := (mul_eq_zero.mp hc).resolve_left hs
  have ha : A 0 2 = X (center v (center v (center v x))) := by
    apply congrArg X
    simp [curve,center,line]
    module
  have hb : A 0 1 = X (center v (center v x)) := by
    apply congrArg X
    simp [curve,center,line]
    module
  have hd : A 0 0 = X (center v x) := by simp [A,curve,center,line]
  have he' : A 0 (-1) = X x := by simp [A,curve,center,line]
  rw [ha,hb,hd,he'] at hz
  change delta (center v) (delta (center v) (delta (center v) X)) x = 0
  unfold delta
  linear_combination hz

end LinearTest.Star
