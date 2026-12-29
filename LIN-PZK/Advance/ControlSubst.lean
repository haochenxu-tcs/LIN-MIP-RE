import Advance.OuterG0
import Advance.ExpandControls

/-! Fixed substitutions for every signed chart path. A substitution is
defined in the free alphabet by expanding individual letters. The same
substitution will then be evaluated both in the concrete matrix group
and on the Hamming limit of the observed permutations. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace LinearTest.Hon.Generate.OuterKit
open Test Words Atom Equiv Filter Decomp
open scoped Classical Topology

variable {D I G : Type} [Group G]

def substitute (f : I → W I) : W I → W I
  | [] => []
  | (x,b) :: w => (if b then f x else Test.inv (f x)) ++ substitute f w

def expandBy (f : D × Bool → I → W I) : W D → W I → W I
  | [], t => t
  | z :: w, t => substitute (f z) (expandBy f w t)

theorem substitute_eq (R : I → G) (u : G) (f : I → W I)
    (hf : ∀ i, word (orient R) (f i) = u * R i * u⁻¹) (t : W I) :
    word (orient R) (substitute f t) = u * word (orient R) t * u⁻¹ := by
  induction t with
  | nil => simp [substitute,word]
  | cons z t ih =>
    rcases z with ⟨j,b⟩
    rw [substitute,MarkerWord.append,ih,word]
    cases b <;> simp only [inv_eval,hf,orient,Bool.false_eq_true,ite_false,ite_true] <;> group

theorem expandBy_eq (U : D → G) (R : I → G) (f : D × Bool → I → W I)
    (hf : ∀ z i, word (orient R) (f z i) = orient U z * R i * (orient U z)⁻¹)
    (w : W D) (t : W I) :
    word (orient R) (expandBy f w t) =
      word (orient U) w * word (orient R) t * (word (orient U) w)⁻¹ := by
  induction w with
  | nil => simp [expandBy,word]
  | cons z w ih =>
    rw [expandBy,substitute_eq _ _ _ (hf z),ih,word]
    group

variable {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {U : ∀ i, D → Perm (X i)} {R : ∀ i, I → Perm (X i)}

theorem readWord (w : W I) :
    word (orient (read l R)) w = project l (fun i => word (orient (R i)) w) := by
  rw [← Recovery.eval_word,read_lift]
  simp only [Recovery.eval_word]

theorem project_iff {x y : ∀ i, Perm (X i)} :
    project l x = project l y ↔ Near l x y := project_eq _ _

theorem project_commute {x y z : ∀ i, Perm (X i)} :
    project l z = project l x * project l y * (project l x)⁻¹ ↔
      Near l (fun i => x i * y i) (fun i => z i * x i) := by
  rw [← project_iff]
  change _ ↔ project l (x * y) = project l (z * x)
  rw [map_mul,map_mul,eq_mul_inv_iff_mul_eq,eq_comm]

theorem limit_conjugate (f : D × Bool → I → W I)
    (hf : ∀ z j, word (orient (read l R)) (f z j) =
      orient (read l U) z * read l R j * (orient (read l U) z)⁻¹)
    (w : W D) (t : W I) :
    Near l (fun i => word (orient (U i)) w * word (orient (R i)) t)
      (fun i => word (orient (R i)) (expandBy f w t) * word (orient (U i)) w) := by
  apply project_commute.mp
  rw [← readWord,← readWord,← readWord]
  exact expandBy_eq _ _ _ hf _ _

theorem limit_letter (f : D × Bool → I → W I)
    (hf : ∀ z j, word (orient (read l R)) (f z j) =
      orient (read l U) z * read l R j * (orient (read l U) z)⁻¹)
    (w : W D) (j : I) :
    Near l (fun i => word (orient (U i)) w * R i j)
      (fun i => word (orient (R i)) (expandBy f w [(j,true)]) * word (orient (U i)) w) := by
  have hh := limit_conjugate f hf w [(j,true)]
  simpa only [word,orient,ite_true,mul_one] using hh

end LinearTest.Hon.Generate.OuterKit
