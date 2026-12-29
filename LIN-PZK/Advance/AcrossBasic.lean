import Advance.ExpandMatch
import LinearTest.ChartClose

/-! # Near bijections between marked components

The ambient permutation is unrestricted outside the common part. The
origin and target have their own normalized counting measures. No bound
on their relative masses in the ambient set is required. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery
open scoped Classical Topology

variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

def Typical (P : ∀ i, X i → Prop) :=
  Tendsto (fun i => density {x | ¬P i x}) atTop (𝓝 0)

namespace Typical
variable {P R : ∀ i, X i → Prop}

theorem mono (h : Typical P) (h' : ∀ i x, P i x → R i x) : Typical R := by
  refine squeeze_zero (fun _ => density_nonneg _) ?_ h
  intro i
  unfold density
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card
    (fun x hx => mem_points.mpr (fun hp => mem_points.mp hx (h' i x hp))))

theorem conj (h : Typical P) (h' : Typical R) : Typical (fun i x => P i x ∧ R i x) := by
  have ht := h.add h'
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => density_nonneg _) ?_ ht
  intro i
  apply density_union_bound
  intro x hx
  exact or_iff_not_imp_left.mpr fun hh hr => hx ⟨not_not.mp hh,hr⟩

theorem pre (h : Typical P) (p : ∀ i, Perm (X i)) : Typical (fun i x => P i (p i x)) := by
  apply Tendsto.congr' _ h
  filter_upwards with i
  unfold density
  congr 2
  rw [← Finset.card_image_of_injective (points {x | ¬P i (p i x)}) (p i).injective]
  congr 1
  ext x
  simp only [Finset.mem_image,mem_points,Set.mem_setOf_eq]
  constructor
  · intro hx
    exact ⟨(p i)⁻¹ x,by rw [Perm.apply_inv_self]; exact hx,Perm.apply_inv_self _ _⟩
  · rintro ⟨y,hy,rfl⟩
    exact hy

theorem equal {p q : ∀ i, Perm (X i)} (e : Close atTop p q) :
    Typical (fun i x => p i x = q i x) := e

end Typical

structure Link (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i) (U : ∀ i, Perm (Z i)) : Prop where
  forward : Tendsto (fun i => density {x | U i (e i x) ∉ Set.range (f i)}) atTop (𝓝 0)
  reverse : Tendsto (fun i => density {y | (U i)⁻¹ (f i y) ∉ Set.range (e i)}) atTop (𝓝 0)

def metric {X Y Z : Type} [Fintype X] (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z)
    (p : Perm X) (q : Perm Y) : ℝ :=
  density {x | ¬∃ y, U (e x) = f y ∧ U (e (p x)) = f (q y)}

structure Square (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i) (U : ∀ i, Perm (Z i))
    (p : ∀ i, Perm (X i)) (q : ∀ i, Perm (Y i)) : Prop where
  link : Link e f U
  comm : Tendsto (fun i => density {x | ¬∃ y, U i (e i x) = f i y ∧
    U i (e i (p i x)) = f i (q i y)}) atTop (𝓝 0)

variable {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {p p' : ∀ i, Perm (X i)} {q q' : ∀ i, Perm (Y i)}

theorem Link.symm (h : Link e f U) : Link f e (fun i => (U i)⁻¹) :=
  ⟨h.reverse,by simp only [inv_inv]; exact h.forward⟩

theorem Link.matches (h : Link e f U) : Typical (fun i x => U i (e i x) ∈ Set.range (f i)) :=
  h.forward

theorem Link.ident (e : ∀ i, X i ↪ Z i) : Link e e (fun _ => 1) := by
  constructor <;> simp [density,points,Set.mem_range_self]

theorem Square.good (h : Square e f U p q) :
    Typical (fun i x => ∃ y, U i (e i x) = f i y ∧ U i (e i (p i x)) = f i (q i y)) :=
  h.comm

theorem Link.unit (h : Link e f U) : Square e f U (fun _ => 1) (fun _ => 1) := by
  refine ⟨h,h.matches.mono ?_⟩
  rintro i x ⟨y,hy⟩
  exact ⟨y,hy.symm,hy.symm⟩

theorem Square.identity (e : ∀ i, X i ↪ Z i) (p : ∀ i, Perm (X i)) :
    Square e e (fun _ => 1) p p := by
  refine ⟨Link.ident e,?_⟩
  have he : ∀ i, {x | ¬∃ y, (1 : Perm (Z i)) (e i x) = e i y ∧
      (1 : Perm (Z i)) (e i (p i x)) = e i (p i y)} = ∅ := by
    intro i
    ext x
    exact iff_of_false (fun h => h ⟨x,rfl,rfl⟩) (fun h => h)
  simp_rw [he]
  simp [density,points]

theorem Square.mul (h : Square e f U p q) (g : Square e f U p' q') :
    Square e f U (fun i => p i * p' i) (fun i => q i * q' i) := by
  refine ⟨h.link,(g.good.conj (h.good.pre p')).mono ?_⟩
  rintro i x ⟨⟨y,hy,hy'⟩,z,hz,hz'⟩
  have he := (f i).injective (hz.symm.trans hy')
  subst z
  exact ⟨y,hy,hz'⟩

theorem Square.inv (h : Square e f U p q) :
    Square e f U (fun i => (p i)⁻¹) (fun i => (q i)⁻¹) := by
  refine ⟨h.link,(h.good.pre (fun i => (p i)⁻¹)).mono ?_⟩
  rintro i x ⟨y,hy,hy'⟩
  rw [Perm.apply_inv_self] at hy'
  exact ⟨q i y,hy',by rw [Perm.inv_apply_self]; exact hy⟩

theorem Square.source (h : Square e f U p q) (g : Square e f U p' q) :
    Close atTop p p' := by
  refine Typical.mono (P:=_) (R:=fun i x => p i x = p' i x) (h.good.conj g.good) ?_
  rintro i x ⟨⟨y,hy,hy'⟩,z,hz,hz'⟩
  have he := (f i).injective (hz.symm.trans hy)
  subst z
  exact (e i).injective ((U i).injective (hy'.trans hz'.symm))

end LinearTest.Path
