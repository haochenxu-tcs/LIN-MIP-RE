import Advance.OuterPerm
import Advance.OuterFactor
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Normalized Hamming limit groups. All point permutations are kept in
one ambient group modulo sequences converging to the identity. This
retains the normalizers even when they do not belong to the root group. -/
noncomputable section
namespace LinearTest.Hon.Generate.OuterKit
open Hamming Filter Equiv
open scoped Topology Classical

variable {X : ℕ → Type} [∀ n, Fintype (X n)] {l : Filter ℕ}
    {I : Type} {R : Set (FreeGroup I)} {v : ∀ n, I → Perm (X n)}

def sample (X : ℕ → Type) (n : ℕ) : (∀ i, Perm (X i)) →* Perm (X n) where
  toFun f := f n
  map_mul' _ _ := rfl
  map_one' := rfl

def vanish (X : ℕ → Type) [∀ n, Fintype (X n)] (l : Filter ℕ) :
    Subgroup (∀ i, Perm (X i)) := Sofic.kernel (sample X) l

instance vanish_normal : (vanish X l).Normal := Sofic.normal _ _

abbrev Limit (X : ℕ → Type) [∀ n, Fintype (X n)] (l : Filter ℕ) :=
  (∀ i, Perm (X i)) ⧸ vanish X l

def project (l : Filter ℕ) : (∀ i, Perm (X i)) →* Limit X l :=
  QuotientGroup.mk' _

theorem project_eq (a b : ∀ n, Perm (X n)) : project l a = project l b ↔
    Tendsto (fun n => d (a n) (b n)) l (𝓝 0) := by
  change (a : _ ⧸ vanish X l) = (b : _ ⧸ vanish X l) ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  change Tendsto (fun n => d (a n / b n) 1) l (𝓝 0) ↔ _
  have e (n : ℕ) : d (a n / b n) 1 = d (a n) (b n) := by
    rw [div_eq_mul_inv,← invariant.right (b n) (_ * _),inv_mul_cancel_right,one_mul]
  simp_rw [e]

def read (l : Filter ℕ) (v : ∀ n, I → Perm (X n)) (i : I) : Limit X l :=
  project l (fun n => v n i)

theorem read_lift (x : FreeGroup I) :
    FreeGroup.lift (read l v) x = project l (fun n => FreeGroup.lift (v n) x) := by
  let e : FreeGroup I →* (∀ n, Perm (X n)) := {
    toFun := fun x n => FreeGroup.lift (v n) x
    map_one' := funext fun n => map_one (FreeGroup.lift (v n))
    map_mul' := fun _ _ => funext fun n => map_mul (FreeGroup.lift (v n)) _ _ }
  let q := (project (X:=X) l).comp e
  have h (i : I) : q (FreeGroup.of i) = read l v i := by
    change project l (fun n => FreeGroup.lift (v n) (FreeGroup.of i)) = _
    simp only [FreeGroup.lift.of,read]
  exact (FreeGroup.lift.unique q h).symm

theorem read_equal {a b : FreeGroup I} :
    FreeGroup.lift (read l v) a = FreeGroup.lift (read l v) b ↔
      Tendsto (fun n => d (FreeGroup.lift (v n) a) (FreeGroup.lift (v n) b)) l (𝓝 0) := by
  rw [read_lift,read_lift,project_eq]

theorem read_one {a : FreeGroup I} : FreeGroup.lift (read l v) a = 1 ↔
    Tendsto (fun n => d (FreeGroup.lift (v n) a) 1) l (𝓝 0) := by
  simpa only [map_one] using (read_equal (l:=l) (v:=v) (a:=a) (b:=1))

theorem Models.trueRel (h : Models R v l) : ∀ a ∈ R, FreeGroup.lift (read l v) a = 1 :=
  fun a ha => read_one.mpr (h a ha)

def Models.hom (h : Models R v l) : PresentedGroup R →* Limit X l :=
  PresentedGroup.toGroup h.trueRel

theorem Models.hom_of (h : Models R v l) (i : I) :
    h.hom (PresentedGroup.of i) = read l v i := PresentedGroup.toGroup.of _

theorem Models.hom_range (h : Models R v l) : h.hom.range =
    (FreeGroup.lift (read l v)).range := by
  rw [← range_generated _ _ (PresentedGroup.closure_range_of R),
    ← range_generated (FreeGroup.lift _) _ (FreeGroup.closure_range_of I)]
  simp only [Models.hom_of,FreeGroup.lift.of]

def image (l : Filter ℕ) (v : ∀ n, I → Perm (X n)) :=
  (FreeGroup.lift (read l v)).range

def quotientIso (l : Filter ℕ) (v : ∀ n, I → Perm (X n)) :
    letI := Sofic.normal (fun n => FreeGroup.lift (v n)) l
    (FreeGroup I ⧸ Sofic.kernel (fun n => FreeGroup.lift (v n)) l) ≃* image l v := by
  letI := Sofic.normal (fun n => FreeGroup.lift (v n)) l
  have he : Sofic.kernel (fun n => FreeGroup.lift (v n)) l = (FreeGroup.lift (read l v)).ker := by
    ext x
    exact read_one.symm
  exact (QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivRange _)

theorem Models.imageT (h : Models R v l)
    (ht : RelativeT.Property (PresentedGroup R) ⊤) :
    RelativeT.Property (image l v) ⊤ := by
  unfold image
  rw [← h.hom_range]
  exact Levi.quotient_property ht h.hom.rangeRestrict h.hom.rangeRestrict_surjective

end LinearTest.Hon.Generate.OuterKit
