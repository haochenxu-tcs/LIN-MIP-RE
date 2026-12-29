import LinearTest.InternalUniform

/-! # A single sequence of commutator sublevel sets represents the commutant

The thresholds are independent of the element represented. These sets
are not asserted to be subalgebras.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter Center Finset
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {J : Type} [Fintype J] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ} {P : Equations J}

structure Schedule (U : Ultrafilter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ) where
  k : ℝ
  pos : 0 < k
  ε : ℕ → ℝ
  positive : ∀ i, 0 < ε i
  small : Tendsto ε (U : Filter ℕ) (𝓝 0)
  uniform : ∀ m : ℕ, ∀ᶠ i in (U : Filter ℕ),
    UniformCut (fun j => u j i) k (ε i) (m : ℝ)

theorem Solves.schedule (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P) ⊤) :
    Nonempty (Schedule U u) := by
  classical
  obtain ⟨k,hk,ht⟩ := h.uniform_cut hu hT
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let Q (i n : ℕ) := ∀ m ∈ range (n+1), UniformCut (fun j => u j i) k (r n) (m : ℝ)
  have hq (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), Q i n :=
    (eventually_all_finset _).mpr fun m _ => ht m (by positivity) _ (hr n)
  let d (i : ℕ) := Nat.findGreatest (Q i) i
  have hd (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), Q i (d i) ∧ n ≤ d i := by
    filter_upwards [hq n,hu (eventually_ge_atTop n)] with i hi hi'
    exact ⟨Nat.findGreatest_spec hi' hi,Nat.le_findGreatest hi' hi⟩
  have ht' : Tendsto d (U : Filter ℕ) atTop :=
    tendsto_atTop.mpr fun n => (hd n).mono fun _ hn => hn.2
  have hl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨⟨k,hk,r ∘ d,fun i => hr _,hl.comp ht',?_⟩⟩
  intro m
  exact (hd m).mono (fun i hi => hi.1 m (mem_range.mpr (Nat.lt_succ_of_le hi.2)))

variable (D : Schedule U u)

def Schedule.sets (D : Schedule U u) (i : ℕ) : Set (Matrix (X i) (X i) ℂ) :=
  cut (fun j => u j i) (D.ε i)

theorem Schedule.zero_mem (i : ℕ) : 0 ∈ D.sets i := by
  intro j
  simpa [move,delta] using (D.positive i).le

theorem Schedule.one_mem (i : ℕ) : 1 ∈ D.sets i := by
  intro j
  simpa [move,delta] using (D.positive i).le

theorem Schedule.fixed (B : Seq U X) (hb : ∀ i, B.val i ∈ D.sets i) (j : J) :
    conjMap U (u j) (B : Space U X) = (B : Space U X) := by
  apply (conjMap_fixed_iff _ _).mpr
  exact squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (fun i => hb i j) D.small

theorem Schedule.approx (A : Seq U X) (m : ℕ) (ha : ∀ i, OpBound (A.val i) (m : ℝ)) :
    ∃ B : Seq U X, (∀ i, B.val i ∈ D.sets i) ∧ (∀ i, OpBound (B.val i) (m : ℝ)) ∧
      D.k ^ 2 * dist (A : Space U X) (B : Space U X) ^ 2 ≤
      ∑ j, ‖conjMap U (u j) (A : Space U X) - (A : Space U X)‖ ^ 2 := by
  classical
  have he (i : ℕ) : ∃ B : Matrix (X i) (X i) ℂ, B ∈ D.sets i ∧ OpBound B (m : ℝ) ∧
      (UniformCut (fun j => u j i) D.k (D.ε i) (m : ℝ) →
        D.k^2 * delta (A.val i) B ^ 2 ≤ energy (fun j => u j i) (A.val i) + D.ε i) := by
    by_cases hh : UniformCut (fun j => u j i) D.k (D.ε i) (m : ℝ)
    · obtain ⟨B,hb,hB,hg⟩ := hh _ (ha i)
      exact ⟨B,hB,hb,fun _ => hg⟩
    · exact ⟨0,D.zero_mem i,fun Y => by simp; positivity,fun hx => (hh hx).elim⟩
  choose B hb hB hg using he
  let C : Seq U X := ⟨B,⟨m,by positivity,hB⟩⟩
  refine ⟨C,hb,hB,?_⟩
  have ht := (tendsto_energy u A).add D.small
  rw [add_zero] at ht
  exact le_of_tendsto_of_tendsto (((tendsto_dist A C).pow 2).const_mul (D.k^2))
    ht ((D.uniform m).mono fun i hi => hg i hi)

theorem Schedule.represents (A : Seq U X) :
    (∀ j, conjMap U (u j) (A : Space U X) = (A : Space U X)) ↔
    ∃ B : Seq U X, (∀ i, B.val i ∈ D.sets i) ∧ (A : Space U X) = (B : Space U X) := by
  constructor
  · intro h
    obtain ⟨R,_,ha⟩ := A.property
    obtain ⟨m,hm⟩ := exists_nat_gt R
    obtain ⟨B,hb,_,he⟩ := D.approx A m (fun i Y =>
      (ha i Y).trans (mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)))
    refine ⟨B,hb,dist_eq_zero.mp ?_⟩
    simp only [h,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero] at he
    have hh := nonpos_of_mul_nonpos_right he (pow_pos D.pos 2)
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  · rintro ⟨B,hb,he⟩ j
    rw [he]
    exact D.fixed B hb j

theorem Schedule.commutant_eq :
    commutant U u = {x | ∃ B : Seq U X, (∀ i, B.val i ∈ D.sets i) ∧ (B : Space U X) = x} := by
  ext x
  constructor
  · rintro ⟨A,rfl,h⟩
    obtain ⟨B,hb,he⟩ := (D.represents A).mp (fun j => (conjMap_fixed_iff _ _).mpr (h j))
    exact ⟨B,hb,he.symm⟩
  · rintro ⟨B,hb,rfl⟩
    exact ⟨B,rfl,fun j => (conjMap_fixed_iff _ _).mp (D.fixed B hb j)⟩

end LinearTest.Internal
