import LinearTest.AtomRound

/-! # A single assignment of permutations for signed words (P §2.3, E §6.3) -/
noncomputable section
namespace LinearTest.Atom
open Matrix Finset Words
open scoped BigOperators Classical Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {I G : Type} [Group G] {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {V : U r} {σ : Equiv.Perm (Pt r)} {ε δ e : ℝ}

def orient (Y : I → G) (z : I × Bool) := if z.2 then Y z.1 else (Y z.1)⁻¹

theorem round_family (Y : I → U r) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 4 * lost r (weights (Y i)) ≤ (b i)^2) :
    ∃ S : I → Equiv.Perm (Pt r), ∀ w : List (I × Bool),
      Transport (word (orient Y) w) (word (orient S) w) (w.map fun z => b z.1).sum := by
  choose S hs using fun i => round_of_loss (hl i) (hb i)
  refine ⟨S, fun w => word_transport ?_ w⟩
  rintro ⟨i,t⟩
  cases t
  · exact (hs i).2
  · exact (hs i).1

def N (r : A → ℕ) : ℝ := Fintype.card (Pt r)

omit [DecidableEq A] in
theorem n_pos (r : A → ℕ) [Nonempty (Pt r)] : 0 < N r := by unfold N; positivity

def ham (σ : Equiv.Perm (Pt r)) := moved σ / N r

theorem ham_nonneg (σ : Equiv.Perm (Pt r)) : 0 ≤ ham σ := by
  unfold ham moved N
  positivity

def Carries (V : U r) (σ : Equiv.Perm (Pt r)) (e : ℝ) : Prop :=
  Transport V σ (e * Real.sqrt (N r))

variable [Nonempty (Pt r)]

theorem Carries.moved_le (h : Carries V σ e) : ham σ ≤ 5 * e^2 + 4 * HS.dist₂ V 1^2 := by
  have hp := n_pos r
  have H := Transport.moved_le h
  rw [mul_pow, Real.sq_sqrt hp.le] at H
  change moved σ / N r ≤ 5 * e^2 + 4 * (‖V.val - 1‖ / Real.sqrt (N r))^2
  rw [div_pow, Real.sq_sqrt hp.le,← mul_div_assoc]
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [H]

omit [Nonempty (Pt r)] in
theorem family (Y : I → U r) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 4 * lost r (weights (Y i)) ≤ (b i)^2 * N r) :
    ∃ S : I → Equiv.Perm (Pt r), ∀ w : List (I × Bool),
      Carries (word (orient Y) w) (word (orient S) w) (w.map fun z => b z.1).sum := by
  obtain ⟨S,h⟩ := round_family Y (b := fun i => b i * Real.sqrt (N r))
    (fun i => mul_nonneg (hb i) (Real.sqrt_nonneg _)) (fun i => by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ N r by unfold N; positivity)]
      exact hl i)
  refine ⟨S,fun w => ?_⟩
  have he : (w.map fun z => b z.1 * Real.sqrt (N r)).sum =
      (w.map fun z => b z.1).sum * Real.sqrt (N r) := by
    clear h
    induction w with
    | nil => simp
    | cons a w ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]
  unfold Carries
  rw [← he]
  exact h w

omit [Nonempty (Pt r)] in
theorem uniform_family (Y : I → U r) (he : 0 ≤ ε)
    (h : ∀ i, NearSigns (Y i) (ε^2 * N r)) (hi : ∀ i, NearSigns (Y i)⁻¹ (ε^2 * N r)) :
    ∃ S : I → Equiv.Perm (Pt r), ∀ w : List (I × Bool),
      Carries (word (orient Y) w) (word (orient S) w) (w.length * (6 * ε)) := by
  have hn : 0 ≤ N r := by unfold N; positivity
  obtain ⟨S,hS⟩ := family Y (b := fun _ => 6 * ε) (fun _ => by positivity)
    (fun i => by dsimp only; rw [mul_pow]; linarith only [(h i).loss (hi i), mul_nonneg (sq_nonneg ε) hn])
  refine ⟨S,fun w => ?_⟩
  have hh : (w.map fun _ => 6 * ε).sum = w.length * (6 * ε) := by
    induction w with
    | nil => simp
    | cons a w ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm]
  rw [← hh]
  exact hS w

end LinearTest.Atom
