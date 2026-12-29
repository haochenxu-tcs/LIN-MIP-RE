import LinearTest.Game
import Mathlib.Computability.Halting
import Mathlib.NumberTheory.SumFourSquares

/-!
# Logical and arithmetic steps around the reduction

The gap equivalence is for *every* family of games, with a freely varying
input and strategy at each index. It supplies no family satisfying either
condition. The coding lemmas concern partial-recursive programs, and do not
provide polynomial resource bounds for the particular binary verifier.
-/
namespace LinearTest.Reduction
open Game Filter Nat.Partrec
open scoped Topology

/-- Soundness by sequences, P §§1 and 6. Both the game and both local
dimensions can vary in the sequence. The forward direction only needs
the supremum bound. The reverse direction does not assume attainment. -/
theorem uniform_gap_iff {X : Type*} (G : X → LCS) (yes : X → Prop) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ x, ¬yes x → value (G x) ≤ s) ↔
    ¬ ∃ (x : ℕ → X) (S : ∀ i, Strategy (G (x i))), (∀ i, ¬yes (x i)) ∧
        Tendsto (fun i => 1 - score (S i)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨s, _, hs, hb⟩ ⟨x, S, hx, h⟩
    have he : 1 - s ≤ (0 : ℝ) := ge_of_tendsto h (Eventually.of_forall fun i =>
      sub_le_sub_left (value_le.mp (hb _ (hx i)) (S i)) 1)
    exact (not_le.mpr hs) (sub_nonpos.mp he)
  · classical
    intro hn
    by_contra h
    apply hn
    have hbad (i : ℕ) : ∃ x : X, ¬yes x ∧
        ∃ T : Strategy (G x), 1 - score T ≤ 1 / ((i : ℝ) + 1) := by
      let r : ℝ := 1 / ((i : ℝ) + 1)
      have hr : 0 < r := Nat.one_div_pos_of_nat
      obtain ⟨s, hs, hs'⟩ := exists_between (show max 0 (1 - r) < 1 by
        rw [max_lt_iff]; constructor <;> linarith)
      obtain ⟨hp, hl⟩ := max_lt_iff.mp hs
      by_contra hh
      refine h ⟨s, hp, hs', fun x hx => value_le.mpr fun T => ?_⟩
      by_contra! ht
      exact hh ⟨x, hx, T, show 1 - score T ≤ r by linarith⟩
    choose x hx S hS using hbad
    exact ⟨x, S, hx, squeeze_zero (fun i => sub_nonneg.mpr (score_bounds _).2)
      hS tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- A single rational comparison suffices, even with supremum completeness.
This is the semantic threshold step, without real algebraic decision. -/
theorem rational_threshold {s : ℝ} (hs : s < 1) :
    ∃ q : ℚ, s < (q : ℝ) ∧ (q : ℝ) < 1 ∧
      ∀ G : LCS, (value G = 1 → ∃ S : Strategy G, (q : ℝ) < score S) ∧
        (value G ≤ s → ∀ S : Strategy G, score S ≤ (q : ℝ)) := by
  obtain ⟨q, hl, hu⟩ := exists_rat_btwn hs
  exact ⟨q, hl, hu, fun _ => ⟨fun h => above_threshold.mp (h.symm ▸ hu),
    fun hb S => (value_le.mp hb S).trans hl.le⟩⟩

def PrefixHalts (e : Code) (m : ℕ) : Prop := ∀ j ≤ m, (e.eval j).Dom

/-- A single dovetailing bound suffices for a finite halting prefix. -/
theorem prefix_iff (e : Code) (m : ℕ) :
    PrefixHalts e m ↔ ∃ k, ∀ j ≤ m, ∃ y, y ∈ Code.evaln k e j := by
  constructor
  · intro h
    have h' (j : ℕ) (hj : j ≤ m) : ∃ k, ∃ y, y ∈ Code.evaln k e j := by
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (h j hj)
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
      exact ⟨k, y, hk⟩
    choose k y hk using h'
    let t := Finset.univ.sup (fun j : Fin (m + 1) => k j.val (by omega))
    refine ⟨t, ?_⟩
    intro j hj
    have hle : k j hj ≤ t :=
      Finset.le_sup (f := fun u : Fin (m + 1) => k u.val (by omega))
        (Finset.mem_univ (⟨j, by omega⟩ : Fin (m + 1)))
    exact ⟨y j hj, Code.evaln_mono hle (hk j hj)⟩
  · rintro ⟨k, h⟩ j hj
    obtain ⟨y, hy⟩ := h j hj
    exact Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩

/-- Physical interpretation of the endpoint zero used here. -/
theorem endpoint_zero (e : Code) : PrefixHalts e 0 ↔ (e.eval 0).Dom := by
  simp [PrefixHalts]

/-- Hardwiring a natural-number input into a partial-recursive code. The
conclusion covers all inputs of the new code because it ignores them. -/
theorem hardwire {p : ℕ → Prop} (hp : REPred p) :
    ∃ f : ℕ → Code, Primrec f ∧ ∀ x m, PrefixHalts (f x) m ↔ p x := by
  unfold REPred at hp
  have h := hp.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨fun x => Code.comp c (Code.const x),
    Code.comp_prim.comp (Primrec.const _) Code.const_prim, ?_⟩
  intro x m
  have he (j : ℕ) : ((Code.comp c (Code.const x)).eval j).Dom ↔ p x := by
    rw [Code.eval]
    dsimp only
    rw [Code.eval_const, Part.bind_eq_bind, Part.bind_some]
    rw [hc]
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  exact ⟨fun ht => (he 0).mp (ht 0 (Nat.zero_le _)), fun hs j _ => (he j).mpr hs⟩

/-- Nonnegativity in the integer gate system of P A.1 and E 2.1. -/
theorem four_squares (z : ℤ) :
    0 ≤ z ↔ ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = z := by
  constructor
  · intro hz
    obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares z.toNat
    refine ⟨a,b,c,d,?_⟩
    have he := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa only [Nat.cast_add, Nat.cast_pow, Int.toNat_of_nonneg hz] using he
  · rintro ⟨a,b,c,d,rfl⟩
    positivity

end LinearTest.Reduction
