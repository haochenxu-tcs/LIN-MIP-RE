import LinearTest.ReflectWord

/-!
# Fair multiplication sampling for the fixed marker (P §2.1)

One coin separates the arbitrary word family from a full-support sampler
of marker pairs. All multiplicities are preserved, including those of
empty words and coincidences between different formal relations.
-/
noncomputable section
namespace LinearTest.ReflectWord
open Parity Words Finset Matrix
open scoped BigOperators MatrixGroups Classical

variable {I : Type} {t : ℕ} {R : Type} [CommRing R]

def rel (a : SL(2,R) → List (Lit I)) (u v : SL(2,R)) :=
  a u ++ a v ++ rev (a (u*v))

def Covers (w : Bits t → List (Lit I)) (a : SL(2,R) → List (Lit I)) (c : ℝ) : Prop :=
  ∀ u v, c ≤ (𝔼 z, if w z = rel a u v then (1:ℝ) else 0)

theorem Covers.emit_words {w : Bits t → List (Lit I)} {a : SL(2,R) → List (Lit I)} {c : ℝ}
    (h : Covers w a c) :
    MarkerWord.Covers (fun z => emit (w z)) (fun u => emit (a u)) c := by
  intro u v
  apply (h u v).trans
  apply expect_le_expect
  intro z _
  dsimp only
  by_cases hz : w z = rel a u v
  · simp only [hz, rel, emit_append, emit_rev, if_true, le_refl]
  · rw [if_neg hz]
    split <;> norm_num

variable [Fintype (SL(2,R))]

def slots (R : Type) [CommRing R] [Fintype (SL(2,R))] :=
  Nat.log 2 (Fintype.card (SL(2,R) × SL(2,R))) + 1

def rate (R : Type) [CommRing R] [Fintype (SL(2,R))] : ℝ :=
  (1 / (2 : ℝ)^slots R) / 2

theorem rate_pos (R : Type) [CommRing R] [Fintype (SL(2,R))] : 0 < rate R := by
  unfold rate
  positivity

def samplePair (R : Type) [CommRing R] [Fintype (SL(2,R))] (z : Bits (slots R)) :
    SL(2,R) × SL(2,R) :=
  if h : (slot _ z).val < Fintype.card (SL(2,R) × SL(2,R)) then
    (Fintype.equivFin _).symm ⟨_,h⟩
  else (1,1)

theorem samplePair_surj (R : Type) [CommRing R] [Fintype (SL(2,R))] :
    Function.Surjective (samplePair R) := by
  intro p
  let i := Fintype.equivFin _ p
  have hi : i.val < 2^slots R := i.isLt.trans (Nat.lt_pow_succ_log_self (by decide) _)
  refine ⟨(slot _).symm ⟨i.val,hi⟩, ?_⟩
  simp only [samplePair, Equiv.apply_symm_apply, dif_pos i.isLt]
  exact (Fintype.equivFin _).symm_apply_apply p

def coin (t b : ℕ) : Bits (t+b+1) ≃ Bool × Bits t × Bits b :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_bool,bit_card,pow_add,pow_one,mul_comm 2])

variable (w : Bits t → List (Lit I)) (a : SL(2,R) → List (Lit I))

def test (z : Bits (slots R)) := rel a (samplePair R z).1 (samplePair R z).2

def mix (z : Bits (t + slots R + 1)) : List (Lit I) :=
  let u := coin t (slots R) z
  if u.1 then w u.2.1 else test a u.2.2

theorem mix_length {L K : ℕ} (hw : ∀ z, (w z).length ≤ L) (ha : ∀ u, (a u).length ≤ K)
    (z : Bits (t + slots R + 1)) : (mix w a z).length ≤ max L (3*K) := by
  unfold mix
  dsimp only
  split
  · exact (hw _).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    simp only [test, rel, List.length_append, rev_length]
    exact (Nat.add_le_add (Nat.add_le_add (ha _) (ha _)) (ha _)).trans (by omega)

theorem mix_eval {G : Type} [Group G] (j : G) (hj : j*j=1) (g : I → G)
    (h : ∀ z, word (eval j g) (w z) = 1)
    (hm : ∀ u v, word (eval j g) (a u) * word (eval j g) (a v) = word (eval j g) (a (u*v)))
    (z : Bits (t + slots R + 1)) :
    word (eval j g) (mix w a z) = 1 := by
  unfold mix
  dsimp only
  split
  · exact h _
  · rw [test, rel, MarkerWord.append, MarkerWord.append, eval_rev j hj, hm, mul_inv_cancel]

private theorem expect_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x, y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.sum_prod_type,
    Nat.cast_mul, ← sum_div, div_div_eq_mul_div, div_mul_eq_div_div_swap]

private theorem expect_bit (f : Bool → ℝ) : (𝔼 p, f p) = (f true + f false) / 2 := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]

theorem mix_law (f : List (Lit I) → ℝ) :
    (𝔼 z, f (mix w a z)) = ((𝔼 z, f (w z)) + (𝔼 x, f (test a x))) / 2 := by
  have h : (𝔼 z, f (mix w a z)) = 𝔼 p, f (mix w a ((coin t (slots R)).symm p)) :=
    (Fintype.expect_equiv (coin t (slots R)).symm _ (fun z => f (mix w a z)) (fun _ => rfl)).symm
  rw [h]
  simp only [expect_prod, expect_bit, mix, Equiv.apply_symm_apply, if_true, Bool.false_eq_true,
    if_false, Fintype.expect_const]

theorem loss_transfer (f : List (Lit I) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 z, f (w z)) ≤ 2 * (𝔼 z, f (mix w a z)) := by
  rw [mix_law]
  have hn : 0 ≤ 𝔼 x, f (test a x) := expect_nonneg fun _ _ => hf _
  linarith

theorem covers : Covers (mix w a) a (rate R) := by
  intro u v
  let f : List (Lit I) → ℝ := fun x => if x = rel a u v then 1 else 0
  have hf (x) : 0 ≤ f x := by unfold f; split <;> norm_num
  change rate R ≤ 𝔼 z, f (mix w a z)
  rw [mix_law, rate]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_add_of_nonneg_of_le (expect_nonneg fun _ _ => hf _) _
  rw [Fintype.expect_eq_sum_div_card, bit_card, Nat.cast_pow, Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨x,hx⟩ := samplePair_surj R (u,v)
  exact le_trans (by simp [test,hx,f] : (1:ℝ) ≤ f (test a x))
    (single_le_sum (fun _ _ => hf _) (mem_univ x))

theorem mix_covers : MarkerWord.Covers (fun z => emit (mix w a z)) (fun u => emit (a u)) (rate R) :=
  (covers w a).emit_words

end LinearTest.ReflectWord
