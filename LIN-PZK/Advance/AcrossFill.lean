import Advance.AcrossBasic

/-! Complete the partially defined conjugate to a permutation on the
whole target. The source points discarded for a given p belong to the
union of the original holes and their inverse image by p. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery
open scoped Classical Topology

section Finite
variable {X Y Z : Type} [Fintype Y]

theorem fill (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z) (p : Perm X) :
    ∃ q : Perm Y, ∀ x y y', U (e x) = f y → U (e (p x)) = f y' → q y = y' := by
  let R : Y → Y → Prop := fun y y' => ∃ x, U (e x) = f y ∧ U (e (p x)) = f y'
  have right {y a b : Y} (ha : R y a) (hb : R y b) : a = b := by
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨z,hz,hz'⟩ := hb
    have e' := e.injective (U.injective (hz.trans hx.symm))
    subst z
    exact f.injective (hx'.symm.trans hz')
  have left {y a b : Y} (ha : R a y) (hb : R b y) : a = b := by
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨z,hz,hz'⟩ := hb
    have e' := p.injective (e.injective (U.injective (hz'.trans hx'.symm)))
    subst z
    exact f.injective (hx.symm.trans hz)
  let S := {y : Y | ∃ a, R y a}
  let v (y : S) := Classical.choose y.property
  have hv (y : S) : R y (v y) := Classical.choose_spec y.property
  have hi : Function.Injective v := by
    intro a b he
    have ha := hv a
    rw [he] at ha
    exact Subtype.ext (left ha (hv b))
  let t := Equiv.ofInjective v hi
  refine ⟨t.extendSubtype,?_⟩
  intro x y y' hx hx'
  have hy : y ∈ S := ⟨y',x,hx,hx'⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ hy]
  exact right (hv ⟨y,hy⟩) ⟨x,hx,hx'⟩

end Finite

variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}

theorem Link.complete (h : Link e f U) (p : ∀ i, Perm (X i)) :
    ∃ q : ∀ i, Perm (Y i), Square e f U p q := by
  choose q hq using fun i => fill (e i) (f i) (U i) (p i)
  refine ⟨q,h,(h.matches.conj (h.matches.pre p)).mono ?_⟩
  rintro i x ⟨⟨y,hy⟩,z,hz⟩
  exact ⟨y,hy.symm,by rw [hq i x y z hy.symm hz.symm]; exact hz.symm⟩

end LinearTest.Path
