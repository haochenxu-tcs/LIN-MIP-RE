import Advance.ControlTranslate
import Advance.ControlKaz
import Mathlib.Algebra.Group.Subgroup.Finite

/-! A fixed finite set of genuine chart relations. These impose the
whole central lattice law and inclusion of every central kernel in its
own tested stabilizer. Spelling is needed only for the finite offset
set used in a family, not all possible words in the integral group. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom
open scoped Classical Matrix

variable {r : ℕ} {G : Type} [Group G]
abbrev Law (r : ℕ) := {w : W (Controls r) // word (orient motion) w = 1}

def equalLaw (v w : W (Controls r))
    (e : word (orient motion) v = word (orient motion) w) : Law r :=
  ⟨rel v w, by rw [rel,MarkerWord.append,inv_eval,mul_inv_eq_one,e]⟩

theorem Satisfies.equal {u : Controls r → G} {L : ChartList r} (h : Satisfies u L)
    {v w : W (Controls r)} {e : word (orient motion) v = word (orient motion) w}
    (ha : equalLaw v w e ∈ L) : word (orient u) v = word (orient u) w := by
  have he := h _ ha
  simp only [equalLaw,rel,MarkerWord.append,inv_eval,mul_inv_eq_one] at he
  exact he

def commuteTest (z : Fin r × Controls r) : Law r :=
  equalLaw (move (axis z.1) ++ single z.2) (single z.2 ++ move (axis z.1))
    (by rw [MarkerWord.append,MarkerWord.append,eval_single,move_true]
        exact integral_central _ _)

def offsetTest (z : Lattice r) := equalLaw (move z) (spelling z)
  ((move_true z).trans (spelling_true z).symm)

def basisTest (s : Shape r) (i : Fin r) := equalLaw (spelling (basis s i))
  (guardPath s (basis_path s i).choose)
  ((spelling_true _).trans (basis_path s i).choose_spec.symm)

def commuteList (r : ℕ) : ChartList r := Finset.univ.image commuteTest
def offsetList (F : Finset (Lattice r)) : ChartList r := F.image offsetTest
def basisList (s : Shape r) : ChartList r := Finset.univ.image (basisTest s)

variable {u : Controls r → G} {F : Finset (Lattice r)}

theorem word_comm {a : G} (h : ∀ x, Commute a (u x)) (w : W (Controls r)) :
    Commute a (word (orient u) w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons z w ih =>
    rw [word]
    apply Commute.mul_right _ ih
    rcases z with ⟨x,b⟩
    cases b
    · exact (h x).inv_right
    · exact h x

theorem letter_central (h : Satisfies u (commuteList r)) (i : Fin r) (x : Controls r) :
    Commute (letter u i) (u x) := by
  have hm : commuteTest (i,x) ∈ commuteList r :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he := h.equal hm
  rw [MarkerWord.append,MarkerWord.append,eval_single] at he
  exact he

theorem letter_pair (h : Satisfies u (commuteList r)) (i j : Fin r) :
    Commute (letter u i) (letter u j) :=
  word_comm (letter_central h i) _

theorem shifts_central (h : Satisfies u (commuteList r)) (z : Lattice r)
    (w : W (Controls r)) : Commute (shifts (letter u) z) (word (orient u) w) :=
  shifts_comm _ _ _ (fun j => word_comm (letter_central h j) w)

theorem offset_eval (h : Satisfies u (offsetList F)) {z : Lattice r} (hz : z ∈ F) :
    word (orient u) (move z) = shifts (letter u) z := by
  have hm : offsetTest z ∈ offsetList F := Finset.mem_image_of_mem _ hz
  exact (h.equal hm).trans (spelling_eval u z)

theorem shifts_native (u : Controls r → G) (z : Lattice r) :
    shifts (letter u) z ∈ nativeImage u := by
  unfold shifts
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  apply Subgroup.zpow_mem
  refine ⟨FreeGroup.mk (Draw.translate (axis j)),?_⟩
  rw [Recovery.eval_word,letter,move,rename_eval]
  rfl

theorem shifts_guard (hc : Satisfies u (commuteList r)) (s : Shape r)
    (hb : Satisfies u (basisList s)) (z : Lattice r) (hz : z ᵥ* s.v = 0) :
    shifts (letter u) z ∈ guardImage u s := by
  apply kernel_mem _ (letter_pair hc) s _ _ z hz
  intro i
  have hm : basisTest s i ∈ basisList s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he := hb.equal hm
  rw [spelling_eval,guardPath_eval,← Recovery.eval_word] at he
  exact ⟨_,he.symm⟩

end LinearTest.Hon.Generate.Center
