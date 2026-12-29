import LinearTest.InternalWalk

/-! # Slowly diverging powers implement the conditional expectation

The cap on powers depends only on the tuple and ultrafilter. The same
cap works simultaneously for every divergence rate below it and every
bounded matrix sequence.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter Center Finset
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {U : Ultrafilter ℕ}

private theorem diagonal_cap (hu : (U : Filter ℕ) ≤ atTop)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ m, ∀ᶠ i in (U : Filter ℕ), Q i m) :
    ∃ L : ℕ → ℕ, Tendsto L (U : Filter ℕ) atTop ∧ ∀ᶠ i in (U : Filter ℕ), Q i (L i) := by
  classical
  let L (i : ℕ) := Nat.findGreatest (Q i) i
  have he (m : ℕ) : ∀ᶠ i in (U : Filter ℕ), Q i (L i) ∧ m ≤ L i := by
    filter_upwards [hQ m,hu (eventually_ge_atTop m)] with i hi hmi
    exact ⟨Nat.findGreatest_spec hmi hi,Nat.le_findGreatest hmi hi⟩
  exact ⟨L, tendsto_atTop.mpr fun m => (he m).mono fun _ h => h.2,
    (he 0).mono fun _ h => h.1⟩

variable {J : Type} [Fintype J] [Nonempty J] {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {u : J → ∀ i, unitaryGroup (X i) ℂ}
    {P : Equations J}

def WalkRate (U : Ultrafilter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ) (q : ℝ) : Prop :=
  ∀ (a b : ℕ) (A : Seq U X), dist (powerSeq u (fun _ => a) A : Space U X)
    (powerSeq u (fun _ => b) A : Space U X) ≤ (q^a + q^b) * ‖(A : Space U X)‖

private def uniformCompare (u : J → ∀ i, unitaryGroup (X i) ℂ) (q : ℝ)
    (i r a b : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Matrix (X i) (X i) ℂ, OpBound A (r:ℝ) →
    delta ((lazyMatrix (fun j => u j i) ^ a) A) ((lazyMatrix (fun j => u j i) ^ b) A)
      ≤ (q^a + q^b) * (r:ℝ) + ε

private theorem WalkRate.compare {q : ℝ} (h : WalkRate U u q) (hq : 0 ≤ q)
    (r a b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (U : Filter ℕ), uniformCompare u q i r a b ε := by
  unfold uniformCompare
  apply transfer (by positivity : 0 ≤ (r:ℝ))
  intro A ha
  refine (tendsto_dist (powerSeq u (fun _ => a) A)
    (powerSeq u (fun _ => b) A)).eventually_le_const ?_
  exact ((h a b A).trans (mul_le_mul_of_nonneg_left
    (seq_norm_bound A (by positivity) ha) (by positivity))).trans_lt (lt_add_of_pos_right _ hε)

theorem WalkRate.cap {q : ℝ} (h : WalkRate U u q) (hq : 0 ≤ q) (hq' : q < 1)
    (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ L : ℕ → ℕ, Tendsto L (U : Filter ℕ) atTop ∧
    ∀ b : ℕ → ℕ, Tendsto b (U : Filter ℕ) atTop → (∀ᶠ i in (U : Filter ℕ), b i ≤ L i) →
    ∀ (A : Seq U X) (r : ℕ), (∀ i, OpBound (A.val i) (r:ℝ)) →
    ∀ a : ℕ, dist (powerSeq u (fun _ => a) A : Space U X)
      (powerSeq u b A : Space U X) ≤ q^a * (r:ℝ) := by
  let ε (m : ℕ) := 1/((m:ℝ)+1)
  let Q (i m : ℕ) := ∀ r ∈ range (m+1), ∀ a ∈ range (m+1), ∀ b ∈ range (m+1),
    uniformCompare u q i r a b (ε m)
  have hQ (m : ℕ) : ∀ᶠ i in (U : Filter ℕ), Q i m := by
    refine (eventually_all_finset _).mpr fun r _ => (eventually_all_finset _).mpr fun a _ =>
      (eventually_all_finset _).mpr fun b _ => h.compare hq r a b _ ?_
    unfold ε
    positivity
  obtain ⟨L,hL,he⟩ := diagonal_cap hu Q hQ
  refine ⟨L,hL,fun b hb hb' A r ha a => ?_⟩
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto (fun i => q^(b i)) (U : Filter ℕ) (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').comp hb
  have hlim := ((hpow.const_add (q^a)).mul_const (r:ℝ)).add (ht.comp hL)
  rw [add_zero,add_zero] at hlim
  refine le_of_tendsto_of_tendsto (tendsto_dist (powerSeq u (fun _ => a) A)
    (powerSeq u b A)) hlim ?_
  filter_upwards [he,hb',hL.eventually (eventually_ge_atTop r),
    hL.eventually (eventually_ge_atTop a)] with i hi hbi hri hai
  exact hi r (mem_range.mpr (Nat.lt_succ_of_le hri)) a (mem_range.mpr (Nat.lt_succ_of_le hai))
    (b i) (mem_range.mpr (Nat.lt_succ_of_le hbi)) _ (ha i)

theorem Solves.slow_powers (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P) ⊤) :
    ∃ L : ℕ → ℕ, Tendsto L (U : Filter ℕ) atTop ∧
    ∀ b : ℕ → ℕ, Tendsto b (U : Filter ℕ) atTop → (∀ᶠ i in (U : Filter ℕ), b i ≤ L i) →
    ∀ A : Seq U X, (powerSeq u b A : Space U X) =
      project (action h.multiplicative) (A : Space U X) := by
  obtain ⟨q,hq,hq',hm⟩ := h.mixing hT
  have hr : WalkRate U u q := by
    intro a b A
    rw [add_mul]
    refine (dist_triangle _ (project (action h.multiplicative) (A : Space U X)) _).trans
      (add_le_add (hm a A) ?_)
    rw [dist_comm]
    exact hm b A
  obtain ⟨L,hL,hc⟩ := hr.cap hq hq' hu
  refine ⟨L,hL,fun b hb hb' A => ?_⟩
  obtain ⟨R,_,ha⟩ := A.property
  obtain ⟨r,hr⟩ := exists_nat_gt R
  have he := hc b hb hb' A r fun i Y =>
    (ha i Y).trans (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have ht' := (ht.mul_const (r:ℝ)).add (ht.mul_const ‖(A : Space U X)‖)
  rw [zero_mul,zero_mul,zero_add] at ht'
  apply dist_eq_zero.mp
  refine le_antisymm (ge_of_tendsto ht' (Eventually.of_forall fun a => ?_)) dist_nonneg
  refine (dist_triangle _ (powerSeq u (fun _ => a) A : Space U X) _).trans
    (add_le_add ?_ (hm a A))
  rw [dist_comm]
  exact he a

end LinearTest.Internal
