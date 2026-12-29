import LinearTest.TestPoints

/-! # Uniform point extraction for a sequence of bounded tests -/
noncomputable section
namespace LinearTest.Test
open Atom Words Finset Filter Parity
open scoped Classical BigOperators Topology

section Finite
variable {I A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {Y : I → U r} {S : I → Equiv.Perm (Pt r)} {e : ℝ} {t n L : ℕ}

theorem reads_length {v : Test I} (h : Bounded n L v) (u : W I → Bool) :
    ∀ w ∈ reads u v, w.length ≤ L := by
  cases v with
  | raw v =>
    rw [reads]
    split
    · simpa using (show v.length ≤ L from h)
    · simp
  | mask l =>
    intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact h.2 a ha
  | second a b =>
    simp only [reads,List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl|rfl)
    · exact h.1
    · exact h.2

def used (u : W I → Bool) (v : Bits t → Test I) (i : I) :=
  ∃ z, ∃ w ∈ reads u (v z), ∃ b, (i,b) ∈ w

theorem on_reads (u : W I → Bool) (v : Bits t → Test I) (hn : ∀ z, Bounded n L (v z))
    (he : 0 ≤ e) (h : ∀ i, used u v i →
      Carries (Y i) (S i) e ∧ Carries (Y i)⁻¹ (S i)⁻¹ e) :
    ∀ z, ∀ w ∈ reads u (v z), wordOK Y S (L * e) w := by
  have hw (w : W I) (hu : ∀ a ∈ w, used u v a.1) :
      wordOK Y S (w.length * e) w := by
    induction w with
    | nil =>
      rw [List.length_nil,Nat.cast_zero,zero_mul]
      exact Carries.one r
    | cons z w ih =>
      have ha : Carries (orient Y z) (orient S z) e := by
        have hv := h _ (hu z List.mem_cons_self)
        rcases z with ⟨i,_|_⟩
        · exact hv.2
        · exact hv.1
      rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact ha.mul (ih (fun a ha => hu a (List.mem_cons_of_mem z ha)))
  intro z w hz
  apply Carries.mono (hw w (fun a ha => ⟨z,w,hz,a.2,ha⟩))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast reads_length (hn z) u w hz) he

theorem rounded (u : W I → Bool) (v : Bits t → Test I) (he : 0 ≤ e)
    (hf : ∀ i, used u v i → NearSigns (Y i) (e^2 * N r))
    (hb : ∀ i, used u v i → NearSigns (Y i)⁻¹ (e^2 * N r)) :
    ∃ S : I → Equiv.Perm (Pt r), ∀ i, used u v i →
      Carries (Y i) (S i) (6*e) ∧ Carries (Y i)⁻¹ (S i)⁻¹ (6*e) := by
  have hn : 0 ≤ N r := by unfold N; positivity
  refine Classical.axiomOfChoice (r := fun (i : I) (σ : Equiv.Perm (Pt r)) => used u v i →
    Carries (Y i) σ (6*e) ∧ Carries (Y i)⁻¹ σ⁻¹ (6*e)) ?_
  intro i
  by_cases hi : used u v i
  · have hl : 4 * lost r (weights (Y i)) ≤ (6 * e * Real.sqrt (N r))^2 := by
      rw [mul_pow, Real.sq_sqrt hn,mul_pow]
      linarith only [(hf i hi).loss (hb i hi), mul_nonneg (sq_nonneg e) hn]
    obtain ⟨σ,hσ⟩ := round_of_loss hl (by positivity)
    exact ⟨σ,fun _ => hσ⟩
  · exact ⟨1,fun h => False.elim (hi h)⟩

end Finite

variable {I A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))]
  {t : ℕ → ℕ} {p : ℕ} [Fact p.Prime] {n L : ℕ} {l : Filter ℕ}
  {Y : ∀ i, I i → U (r i)} {y : ∀ i, I i}
  {f : ∀ i, A i → ZMod p} {e : ℕ → ℝ}

theorem point_limit (u : ∀ i, W (I i) → Bool) (v : ∀ i, Bits (t i) → Test (I i))
    (hn : ∀ i z, Bounded n L (v i z))
    (ha : Tendsto (fun i => average (Y i) p (y i) (v i)) l (𝓝 0))
    (hy : Tendsto (fun i => HS.dist₂ (Y i (y i)) (phase (liftColor (r i) (f i)))) l (𝓝 0))
    (he : ∀ i, 0 ≤ e i) (he' : Tendsto e l (𝓝 0))
    (S : ∀ i, I i → Equiv.Perm (Pt (r i)))
    (h : ∀ i j, used (u i) (v i) j →
      Carries (Y i j) (S i j) (e i) ∧ Carries (Y i j)⁻¹ (S i j)⁻¹ (e i)) :
    Tendsto (fun i => 𝔼 z, pointLoss (u i) (S i) (f i) (v i z)) l (𝓝 0) := by
  let c := min (sep p) 1
  have hc : 0 < c := lt_min (sep_pos _) (by norm_num)
  let d := fun i => HS.dist₂ (Y i (y i)) (phase (liftColor (r i) (f i)))
  let b := fun i => budget p n (d i) (L * e i)
  have hl : Tendsto (fun i => (L:ℝ) * e i) l (𝓝 0) := by
    simpa using he'.const_mul (L:ℝ)
  have ht : Tendsto b l (𝓝 0) := by
    simpa [b,budget,d] using
      ((hy.add ((hl.const_mul ((n:ℝ)+2)).const_mul 2)).const_mul (p:ℝ)).const_mul ((2:ℝ)^n+4)
  have hlim := ((ha.const_mul 4).add (((hl.pow 2).const_mul 5).add
    ((ht.pow 2).const_mul 2))).div_const c
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_div] at hlim
  refine squeeze_zero (fun i => expect_nonneg fun z _ => pointLoss_nn _ _ _ _) (fun i => ?_) hlim
  rw [le_div_iff₀ hc,mul_comm]
  exact mean_transfer (le_refl (d i)) (mul_nonneg (Nat.cast_nonneg L) (he i))
    (u i) (v i) (hn i) (on_reads _ _ (hn i) (he i) (h i))

end LinearTest.Test
