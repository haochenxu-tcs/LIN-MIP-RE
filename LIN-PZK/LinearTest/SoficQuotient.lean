import LinearTest.Sofic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # A genuine sofic approximation to the limiting quotient (P §5)
The finitary panel permutations are arbitrary. No finite presentation
for the quotient is required. -/
noncomputable section
namespace LinearTest.Sofic
open Filter Hamming Equiv
open scoped Topology Classical

variable {G : Type} [Group G] [Countable G] {X : ℕ → Type}
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {J : Type} [Countable J]

def lift (σ : ∀ n, G →* Perm (X n)) (r : ℕ → ℕ) (n : ℕ) :=
  (diagonal (X n) (r n)).comp (σ n)

omit [Countable G] [∀ n, Nonempty (X n)] in
theorem pair_dist {Y : Type} [Fintype Y] (f : G →* Perm Y) (a b : G) :
    d (f a) (f b) = d (f (a⁻¹ * b)) 1 := by
  rw [map_mul,map_inv, invariant.symm, ← invariant.left (f a) ((f a)⁻¹ * f b), mul_inv_cancel_left, mul_one]

theorem quotient_model (σ : ∀ n, G →* Perm (X n)) (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (ε : J → ℕ → ℝ)
    (hε : ∀ j, Tendsto (ε j) (U : Filter ℕ) (𝓝 0)) :
    letI : (kernel σ U).Normal := normal σ U
    ∃ (r : ℕ → ℕ) (T : ∀ n, (G ⧸ kernel σ U) → Perm (Fin (r n) → X n)),
      (∀ n, 0 < r n) ∧ Tendsto r (U : Filter ℕ) atTop ∧
      (∀ j, Tendsto (fun n => (r n:ℝ) * ε j n) (U : Filter ℕ) (𝓝 0)) ∧
      (∀ n, T n 1 = 1) ∧
      (∀ g : G, Tendsto (fun n => d (lift σ r n g) (T n g)) (U : Filter ℕ) (𝓝 0)) ∧
      (∀ a b, Tendsto (fun n => d (T n a * T n b) (T n (a*b))) (U : Filter ℕ) (𝓝 0)) ∧
      (∀ a b, a ≠ b → Tendsto (fun n => d (T n a) (T n b)) (U : Filter ℕ) (𝓝 1)) := by
  letI : (kernel σ U).Normal := normal σ U
  obtain ⟨r,hr,ht,he,h0,h1⟩ := amplify σ U hu ε hε
  let Q := G ⧸ kernel σ U
  let q : G →* Q := QuotientGroup.mk' _
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  choose u hu' using hq
  let s : Q → G := fun a => if a = 1 then 1 else u a
  have hs (a : Q) : q (s a) = a := by
    unfold s
    split
    next h => rw [h,map_one]
    next => exact hu' a
  have hd (x y : G) (hxy : q x = q y) :
      Tendsto (fun n => d (lift σ r n x) (lift σ r n y)) (U : Filter ℕ) (𝓝 0) := by
    simp_rw [pair_dist]
    exact h0 _ (QuotientGroup.eq.mp hxy)
  refine ⟨r,fun n a => lift σ r n (s a),hr,ht,he,?_,?_,?_,?_⟩
  · intro n
    change lift σ r n (s 1) = 1
    rw [show s 1 = 1 from if_pos rfl,map_one]
  · intro g
    exact hd g (s (q g)) (hs _).symm
  · intro a b
    have hm := hd (s a * s b) (s (a * b)) (by rw [map_mul,hs,hs,hs])
    simpa only [map_mul] using hm
  · intro a b hab
    simp_rw [pair_dist]
    refine h1 _ ?_
    intro h
    have hh : q (s a) = q (s b) := QuotientGroup.eq.mpr h
    exact hab ((hs a).symm.trans (hh.trans (hs b)))

variable {I : Type}

def letters (S : ∀ n, I → Perm (X n)) (n : ℕ) := FreeGroup.lift (S n)

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem letters_eval (S : ∀ n, I → Perm (X n)) (n : ℕ) (w : Test.W I) :
    letters S n (Words.word (Atom.orient FreeGroup.of) w) = Words.word (Atom.orient (S n)) w := by
  rw [Test.word_map]
  simp only [letters,FreeGroup.lift.of]

theorem countable_words [Countable I] : Countable (FreeGroup I) := by
  unfold FreeGroup
  infer_instance

end LinearTest.Sofic
