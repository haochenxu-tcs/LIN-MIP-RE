import LinearTest.TestAction
import LinearTest.FrameWords

/-! # Fixed conjugation and centrality checks are literal raw branches

The coverage predicates only inspect the word sampler, with no reference to
an operator model. For a conjugation, a single structural word is used across
all inputs. The probability bound is allowed to depend on the fixed word. -/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Parity Filter
open scoped Topology Matrix

section
variable {I J X : Type} [Fintype X] [DecidableEq X]

def rel (a b : W I) := a ++ inv b

def rename (g : J → I) (w : W J) := w.map (fun z => (g z.1,z.2))

theorem rename_eval {G : Type} [Group G] (Y : I → G) (g : J → I) (w : W J) :
    word (orient Y) (rename g w) = word (orient (fun j => Y (g j))) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [show rename g (z::w) = (g z.1,z.2)::rename g w from rfl,word,word,ih]
    rfl

theorem rel_error (Y : I → Matrix.unitaryGroup X ℂ) (a b : W I) :
    HS.dist₂ (word (orient Y) (rel a b)) 1 = HS.dist₂ (word (orient Y) a) (word (orient Y) b) := by
  rw [rel,MarkerWord.append,inv_eval,← HS.invariant.right (word (orient Y) b),
    inv_mul_cancel_right,one_mul]

end

variable {I : ℕ → Type} {t : ℕ → ℕ} {J : Type} {p : ℕ} [Fact p.Prime]
  (v : ∀ i, Bits (t i) → Test (I i)) (y : ∀ i, I i)
  (g : J → ∀ i, I i)

def Covered (a b : ∀ i, W (I i)) : Prop :=
  ∃ C : ℝ, ∀ i, ∀ f : W (I i) → ℝ, (∀ w, 0 ≤ f w) → f (rel (a i) (b i)) ≤ C * rawMean (v i) f

def Commutes (a b : ∀ i, I i) : Prop :=
  Covered v (fun i => [(a i,true),(b i,true)]) (fun i => [(b i,true),(a i,true)])

def Moves (a : ∀ i, I i) : Prop :=
  ∀ j (s : Bool), ∃ w : W J, Covered v
    (fun i => [(a i,!s),(g j i,true),(a i,s)]) (fun i => rename (fun k => g k i) w)

variable (R : ∀ i, ReflectSL.Native (I i) p)
    (ha : Tendsto (fun i => ReflectSL.error (R i) (fun z => compile p (y i) (v i z))) atTop (𝓝 0))

include ha

theorem fixed_error_limit {a b : ∀ i, W (I i)} (h : Covered v a b) :
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    Tendsto (fun i => HS.dist₂
      (word (orient (ReflectSL.unitary (R i))) (a i))
      (word (orient (ReflectSL.unitary (R i))) (b i))) atTop (𝓝 0) := by
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  obtain ⟨C,hC⟩ := h
  let Y := fun i => ReflectSL.unitary (R i)
  let D := fun i w => HS.dist₂ (word (orient (Y i)) w) 1 ^ 2
  have hh (i) : rawMean (v i) (D i) ≤ ReflectSL.error (R i) (fun z => compile p (y i) (v i z)) := by
    unfold rawMean ReflectSL.error
    apply expect_le_expect
    intro z _
    dsimp only
    cases v i z with
    | raw w => exact le_rfl
    | mask _ | second _ _ => exact sq_nonneg _
  have ht : Tendsto (fun i => rawMean (v i) (D i)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => ?_) hh ha
    apply expect_nonneg
    intro z _
    cases v i z with
    | raw w => exact sq_nonneg _
    | mask _ | second _ _ => exact le_rfl
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  have hu := squeeze_zero (fun i => show 0 ≤ D i (rel (a i) (b i)) from sq_nonneg _)
    (fun i => hC i (D i) (fun w => sq_nonneg _)) ht'
  simpa only [D,Y,rel_error,Real.sqrt_sq (HS.invariant.nonneg _ _),Real.sqrt_zero] using hu.sqrt

theorem central_limit {a b : ∀ i, I i} (h : Commutes v a b) {l : Filter ℕ} (hl : l ≤ atTop) :
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    Frame.AsymComm l (fun i => ReflectSL.unitary (R i) (a i))
      (fun i => ReflectSL.unitary (R i) (b i)) := by
  letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
  letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
  have hh := fixed_error_limit v y R ha (show Covered v _ _ from h)
  simpa only [word,mul_one,orient,if_true] using hh.mono_left hl

theorem moves_limit {a : ∀ i, I i} (h : Moves v g a) {l : Filter ℕ} (hl : l ≤ atTop) (s : Bool) :
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    Frame.Conjugates l (fun j i => ReflectSL.unitary (R i) (g j i))
      (fun i => orient (ReflectSL.unitary (R i)) (a i,s)) := by
  intro j
  obtain ⟨w,hw⟩ := h j s
  refine ⟨w,?_⟩
  have hh := (fixed_error_limit v y R ha hw).mono_left hl
  cases s <;> simpa [rename_eval,word,orient,mul_assoc] using hh

end LinearTest.Test
