import Advance.AcrossCost
import Advance.AcrossFill

/-! The restrictions of ambient permutations can be reversed, composed,
and multiplied in the two component coordinates. Completing a partial
conjugate in two different ways gives asymptotically the same result. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery
open scoped Classical Topology

variable {X Y Z W : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (W i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (W i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {g : ∀ i, W i ↪ Z i}
    {U V : ∀ i, Perm (Z i)} {p p' : ∀ i, Perm (X i)} {q q' : ∀ i, Perm (Y i)}
    {r : ∀ i, Perm (W i)}

theorem Square.symm (h : Square e f U p q) :
    Square f e (fun i => (U i)⁻¹) q p := by
  refine ⟨h.link.symm,(h.link.symm.pull h.good).mono ?_⟩
  rintro i y ⟨x,hx,z,hz,hz'⟩
  have he : z = y := (f i).injective (hz.symm.trans (by rw [← hx,Perm.apply_inv_self]))
  subst z
  exact ⟨x,hx,by rw [← hz',Perm.inv_apply_self]⟩

theorem Square.unique (h : Square e f U p q) (h' : Square e f U p q') :
    Close atTop q q' :=
  h.symm.source h'.symm

theorem Square.congr (h : Square e f U p q) (hp : Close atTop p p') (hq : Close atTop q q') :
    Square e f U p' q' := by
  refine ⟨h.link,(h.good.conj ((Typical.equal hp).conj
    (h.link.pull (Typical.equal hq)))).mono ?_⟩
  rintro i x ⟨⟨y,hy,hy'⟩,hx,z,hz,hz'⟩
  have he := (f i).injective (hz.symm.trans hy)
  subst z
  exact ⟨y,hy,by rw [← hx,← hz']; exact hy'⟩

theorem Link.compose (h : Link e f U) (h' : Link f g V) :
    Link e g (fun i => V i * U i) := by
  constructor
  · refine Typical.mono (R:=fun i x => (V i * U i) (e i x) ∈ Set.range (g i))
      (h.pull h'.matches) ?_
    rintro i x ⟨y,hy,hy'⟩
    rw [Perm.mul_apply,hy]
    exact hy'
  · refine Typical.mono (R:=fun i z => (V i * U i)⁻¹ (g i z) ∈ Set.range (e i))
      (h'.symm.pull h.symm.matches) ?_
    rintro i z ⟨y,hy,hy'⟩
    rw [_root_.mul_inv_rev,Perm.mul_apply,hy]
    exact hy'

theorem Square.comp (h : Square e f U p q) (h' : Square f g V q r) :
    Square e g (fun i => V i * U i) p r := by
  refine ⟨h.link.compose h'.link,(h.good.conj (h.link.pull h'.good)).mono ?_⟩
  rintro i x ⟨⟨y,hy,hy'⟩,y',he,z,hz,hz'⟩
  have hyy := (f i).injective (he.symm.trans hy)
  subst y'
  exact ⟨z,by rw [Perm.mul_apply,hy]; exact hz,by rw [Perm.mul_apply,hy']; exact hz'⟩

end LinearTest.Path
