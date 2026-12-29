import Theorem9_1

/-! Exact maxima at a given input length for the compiled verifier. -/
noncomputable section
namespace LIN91
open PZK (Word)
open Finset
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

def words (n : ℕ) : Finset Word :=
  univ.image (List.ofFn : (Fin n → Bool) → Word)

@[simp] theorem mem_words {x : Word} {n : ℕ} : x ∈ words n ↔ x.length = n := by
  rw [words,mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact List.length_ofFn
  · intro h
    subst n
    exact ⟨x.get,mem_univ _,List.ofFn_get x⟩

theorem card_words (n : ℕ) : (words n).card = 2^n := by
  rw [words,card_image_of_injective _ List.ofFn_injective,card_univ]
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem words_nonempty (n : ℕ) : (words n).Nonempty :=
  ⟨List.replicate n false,mem_words.mpr List.length_replicate⟩

def worst (f : Word → ℕ) (n : ℕ) := (words n).sup f

theorem le_worst (f : Word → ℕ) {x : Word} {n : ℕ} (h : x.length = n) :
    f x ≤ worst f n := Finset.le_sup (f := f) (mem_words.mpr h)

theorem worst_attained (f : Word → ℕ) (n : ℕ) :
    ∃ x : Word, x.length = n ∧ worst f n = f x := by
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup (words n) (words_nonempty n) f
  exact ⟨x,mem_words.mp hx,he⟩

theorem worst_max (f g : Word → ℕ) (n : ℕ) :
    worst (fun x => max (f x) (g x)) n = max (worst f n) (worst g n) := by
  apply le_antisymm
  · obtain ⟨x,hx,he⟩ := worst_attained (fun x => max (f x) (g x)) n
    rw [he]
    exact max_le_max (le_worst f hx) (le_worst g hx)
  · apply max_le
    · obtain ⟨x,hx,he⟩ := worst_attained f n
      rw [he]
      exact (le_max_left _ _).trans (le_worst (fun y => max (f y) (g y)) hx)
    · obtain ⟨x,hx,he⟩ := worst_attained g n
      rw [he]
      exact (le_max_right _ _).trans (le_worst (fun y => max (f y) (g y)) hx)

private theorem worst_bound (f : Word → ℕ) {n : ℕ} {B : ℝ}
    (h : ∀ x, x.length = n → (f x : ℝ) ≤ B) : (worst f n : ℝ) ≤ B := by
  obtain ⟨x,hx,he⟩ := worst_attained f n
  rw [he]
  exact h x hx

variable (V : PZK.Compiled.Program)

/-- Every tape has positive probability. A variable occurs exactly when
it is a port of a row drawn by some tape. -/
def activeRows (x : Word) := univ.image (V.game x).draw
def activeVars (x : Word) :=
  (activeRows V x).biUnion fun i => univ.image ((V.game x).port i)

theorem activeRows_eq (x : Word) : activeRows V x = univ := by
  ext i
  obtain ⟨z,hz⟩ := (V.source.full x).1 i
  exact iff_of_true (mem_image.mpr ⟨z,mem_univ _,hz⟩) (mem_univ _)

theorem activeVars_eq (x : Word) : activeVars V x = univ := by
  ext u
  obtain ⟨i,j,hj⟩ := (V.source.full x).2 u
  rw [activeVars,activeRows_eq]
  exact iff_of_true (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_univ _,hj⟩⟩) (mem_univ _)

def qA := worst V.aliceBits
def qB := worst V.bobBits
def r := worst V.randomness
def rowCount := worst fun x => (activeRows V x).card
def varCount := worst fun x => (activeVars V x).card

structure Costs : Prop where
  length : ∃ D : ℝ, ∀ n : ℕ, 2 ≤ n →
    (max (max (qA V n) (qB V n)) (r V n) : ℕ) ≤ PZK.sharp n + D
  size : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
    (rowCount V n : ℝ) ≤ K * PZK.scale n ∧ (varCount V n : ℝ) ≤ K * PZK.scale n

theorem costs : Costs V := by
  constructor
  · obtain ⟨D,hD⟩ := V.lengths
    refine ⟨D,fun n hn => ?_⟩
    rw [qA,qB,r,← worst_max,← worst_max]
    apply worst_bound
    intro x hx
    subst n
    exact hD x hn
  · obtain ⟨K,hK,h⟩ := V.source.size.size
    refine ⟨K,hK,fun n hn => ⟨?_,?_⟩⟩
    · apply worst_bound
      intro x hx
      subst n
      rw [activeRows_eq,card_univ,Fintype.card_fin]
      exact (h x hn).1
    · apply worst_bound
      intro x hx
      subst n
      rw [activeVars_eq,card_univ,Fintype.card_fin]
      exact (h x hn).2

end LIN91
