import Reduction

/-!
# A sufficient condition using just the number of source coins

For a dyadic row sampler, each positive row has at least one tape.
In the five-share construction we can use representatives of tapes to
name both questions. No bound on the sizes of the original names is
needed. No assumption is made about which of the original names occur.
-/

noncomputable section
namespace PZK
open LinearTest.Game Blocks

def ShortTape (F : Family) : Prop :=
  ∃ D : ℝ, ∀ x : Word, 2 ≤ x.length → ((F x).tape : ℝ) ≤ sharp x.length + D

theorem support_of_tapes (G : LCS) : supp G ≤ 2 ^ G.tape :=
  (Fintype.card_le_of_surjective (base G) (base_surj G)).trans_eq (Sampling.tape_card _)

theorem sharp_exp {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ^ sharp n = scale n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < bits n := zero_lt_one.trans_le (bits_one hn)
  rw [sharp, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) hl]
  unfold scale
  congr 1
  exact Real.rpow_logb (by norm_num) (by norm_num) hn'

theorem ShortTape.sparse {F : Family} (ht : ShortTape F) : Sparse F := by
  obtain ⟨D,hD⟩ := ht
  refine ⟨(2:ℝ)^D, by positivity, fun x hx => ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (hD x hx)
  rw [Real.rpow_natCast,Real.rpow_add (by norm_num : (0:ℝ) < 2), sharp_exp hx, mul_comm] at h
  refine le_trans ?_ h
  exact_mod_cast support_of_tapes (F x)

theorem ShortTape.output {F : Family} (ht : ShortTape F) (h : ∀ x, ArityFour (F x)) :
    Sharp (transform F h) := by
  obtain ⟨K,hK,hk⟩ := ht.sparse
  obtain ⟨D,hD⟩ := ht
  constructor
  · refine ⟨D + 10, fun x hx => ?_⟩
    have hb := block_bounds (F x) (h x)
    have hs : Nat.clog 2 (supp (F x)) ≤ (F x).tape :=
      (Nat.le_pow_iff_clog_le (by decide : 1 < (2:ℕ))).mp (support_of_tapes (F x))
    have hg : cost (transform F h x) ≤ (F x).tape + 10 := by
      change max (question (game (F x) (h x))) ((game (F x) (h x)).tape + 2) ≤ _
      exact max_le (by have := hb.2.2.1; omega) hb.2.2.2.le
    calc
      _ ≤ ((F x).tape : ℝ) + 10 := by exact_mod_cast hg
      _ ≤ _ := by rw [← add_assoc]; exact add_le_add (hD x hx) le_rfl
  · refine ⟨256*K, by positivity, fun x hx => ?_⟩
    obtain ⟨hr,hv,_⟩ := block_bounds (F x) (h x)
    have hmul := mul_le_mul_of_nonneg_left (hk x hx) (by norm_num : (0:ℝ) ≤ 256)
    rw [mul_assoc]
    change ((game (F x) (h x)).rows : ℝ) ≤ _ ∧ ((game (F x) (h x)).vars : ℝ) ≤ _
    exact ⟨le_trans (by exact_mod_cast hr) hmul, le_trans (by exact_mod_cast hv) hmul⟩

/-- The width and a bound on the length of the row tape suffice. This
premise does not constrain the source question length, row or variable
counts, the completeness witness, or the form of its joint distribution. -/
def ShortTapeLower : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ L ∈ RE, ∃ F : Family,
    Uniform F ∧ (∀ x, ArityFour (F x)) ∧ ShortTape F ∧
    (∀ x, L x → attained (F x)) ∧ (∀ x, ¬ L x → value (F x) ≤ s)

theorem SparseLower.short (p : SparseLower) : ShortTapeLower := by
  obtain ⟨s,hp,hs,h⟩ := p
  refine ⟨s,hp,hs,fun L hL => ?_⟩
  obtain ⟨F,u,w,b,hy,hn⟩ := h L hL
  obtain ⟨D,hD⟩ := b.length
  refine ⟨F,u,w,⟨D,fun x hx => ?_⟩,hy,hn⟩
  exact (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans (le_max_right _ _))).trans (hD x hx)

theorem theorem_10_1_of_short_tape (p : ShortTapeLower) : Theorem10_1 := by
  obtain ⟨s,hp,hs,h⟩ := p
  obtain ⟨C,hc,hl⟩ := loss_bound
  obtain ⟨hpos,hlt⟩ := threshold hp hs hc
  apply of_precise hpos hlt
  intro L hL
  obtain ⟨F,u,w,b,hy,hn⟩ := h L hL
  exact promote_output hc hl u w (b.output w) hy hn

end PZK
