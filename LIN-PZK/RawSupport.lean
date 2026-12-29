import Simulation
import LinearTest.Game

/-!
## From a perfect finite-dimensional strategy to exact simulation

The agreement test only sees incidences. Positivity and the POVM completeness
identities allow us to transport a nonzero marginal to another question on the
opposite side, even for question pairs that the verifier never asks.
-/
namespace PZK.Simulation
open LinearTest.Game Matrix Finset
open scoped BigOperators Kronecker
variable {G : LCS} {H : Type} {ℓ : Fin G.vars → H → Bool} {z : Fin G.vars}

theorem successful_simulation {r : Fin G.rows} (shape : Shape ℓ z (G.port r) (G.rhs r))
    (i : Fin (G.arity r)) (c : Coins) :
    accepts (G:=G) r i (simulate z (G.port r i) (G.port r) (G.rhs r) c).1
      (simulate z (G.port r i) (G.port r) (G.rhs r) c).2 = true := by
  have h := simulated_valid shape (G.port r i) c
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.1, beq_iff_eq.mpr (h.2.2.2 i rfl)⟩

private theorem pointwise {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : 𝔼 i, f i = 1) (hle : ∀ i, f i ≤ 1) (i : X) : f i = 1 := by
  have hp : 0 ≤ fun j => 1 - f j := fun j => sub_nonneg.mpr (hle j)
  have he : 𝔼 j, (1 - f j) = 0 := by
    rw [expect_sub_distrib, Fintype.expect_const, h, sub_self]
  exact (sub_eq_zero.mp (congrFun ((Fintype.expect_eq_zero_iff_of_nonneg hp).mp he) i)).symm

variable (S : Strategy G)

theorem wins_incidence (hs : score S = 1) (hfull : Function.Surjective G.draw)
    (r : Fin G.rows) (i : Fin (G.arity r)) :
    win S.state (S.alice r) (S.bob (G.port r i)) (accepts (G := G) r i) = 1 := by
  have hrow (r : Fin G.rows) : rowWin S r ≤ 1 := by
    haveI : NeZero (G.arity r) := ⟨(G.positive r).ne'⟩
    exact expect_le univ_nonempty (fun _ _ => (win_bounds _ _ _ _).2)
  have hr : rowWin S r = 1 := by
    obtain ⟨x,rfl⟩ := hfull r
    exact pointwise (f := fun x => rowWin S (G.draw x)) hs (fun _ => hrow _) x
  haveI : NeZero (G.arity r) := ⟨(G.positive r).ne'⟩
  unfold rowWin at hr
  exact pointwise hr (fun _ => (win_bounds _ _ _ _).2) i

theorem accepted_on_support (hs : score S = 1) (hfull : Function.Surjective G.draw)
    (r : Fin G.rows) (i : Fin (G.arity r)) (a : Answer G r) (b : Bool)
    (h : born S.state (S.alice r) (S.bob (G.port r i)) a b ≠ 0) :
    LinearTest.Game.parity a = G.rhs r ∧ a i = b := by
  let μ := born S.state (S.alice r) (S.bob (G.port r i))
  let p := accepts (G := G) r i
  have le (x y) : (if p x y then μ x y else 0) ≤ μ x y := by
    split
    · exact le_rfl
    · exact born_nonneg _ _ _ _ _
  have same : (∑ x, ∑ y, if p x y then μ x y else 0) = ∑ x, ∑ y, μ x y :=
    (wins_incidence S hs hfull r i).trans (born_total _ _ _).symm
  have atA := (sum_eq_sum_iff_of_le (fun x _ => sum_le_sum (fun y _ => le x y))).mp
    same a (mem_univ _)
  have atAB := (sum_eq_sum_iff_of_le (fun y _ => le a y)).mp atA b (mem_univ _)
  have hp : p a b = true := by
    by_contra hen
    rw [if_neg hen] at atAB
    exact h atAB.symm
  simpa [p,accepts] using hp

private theorem alice_marginal (r : Fin G.rows) (a : Answer G r) (u : Fin G.vars) :
    ∑ b, born S.state (S.alice r) (S.bob u) a b =
    (S.state.density * ((S.alice r).effect a ⊗ₖ (1 : Matrix (Fin S.bobDim) (Fin S.bobDim) ℂ))).trace.re := by
  have ht : (∑ b, (S.alice r).effect a ⊗ₖ (S.bob u).effect b) =
      (S.alice r).effect a ⊗ₖ (1 : Matrix (Fin S.bobDim) (Fin S.bobDim) ℂ) := by
    rw [← (S.bob u).complete]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]
  simp only [born, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ht]

private theorem bob_marginal (u : Fin G.vars) (b : Bool) (r : Fin G.rows) :
    ∑ a, born S.state (S.alice r) (S.bob u) a b =
    (S.state.density * ((1 : Matrix (Fin S.aliceDim) (Fin S.aliceDim) ℂ) ⊗ₖ (S.bob u).effect b)).trace.re := by
  have ht : (∑ a, (S.alice r).effect a ⊗ₖ (S.bob u).effect b) =
      (1 : Matrix (Fin S.aliceDim) (Fin S.aliceDim) ℂ) ⊗ₖ (S.bob u).effect b := by
    rw [← (S.alice r).complete]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
  simp only [born, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ht]

theorem change_bob {r : Fin G.rows} {a : Answer G r} {u : Fin G.vars} {b : Bool}
    (h : born S.state (S.alice r) (S.bob u) a b ≠ 0) (v : Fin G.vars) :
    ∃ c, born S.state (S.alice r) (S.bob v) a c ≠ 0 := by
  have he : ∑ c, born S.state (S.alice r) (S.bob v) a c ≠ 0 := by
    rw [alice_marginal, ← alice_marginal S r a u]
    exact (sum_pos' (f := fun c => born S.state (S.alice r) (S.bob u) a c) (fun _ _ => born_nonneg _ _ _ _ _)
      ⟨b,mem_univ _, (born_nonneg _ _ _ _ _).lt_of_ne h.symm⟩).ne'
  obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨c,hc⟩

theorem change_alice {r : Fin G.rows} {a : Answer G r} {u : Fin G.vars} {b : Bool}
    (h : born S.state (S.alice r) (S.bob u) a b ≠ 0) (q : Fin G.rows) :
    ∃ d, born S.state (S.alice q) (S.bob u) d b ≠ 0 := by
  have he : ∑ d, born S.state (S.alice q) (S.bob u) d b ≠ 0 := by
    rw [bob_marginal, ← bob_marginal S u b r]
    exact (sum_pos' (f := fun d => born S.state (S.alice r) (S.bob u) d b) (fun _ _ => born_nonneg _ _ _ _ _)
      ⟨a,mem_univ _, (born_nonneg _ _ _ _ _).lt_of_ne h.symm⟩).ne'
  obtain ⟨d,_,hd⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨d,hd⟩


private theorem pin_projection {n : ℕ} {p : Fin n → Fin G.vars} {t : Bool}
    (h : Shape ℓ z p t) (hn : n = 1) :
    ∃ i, p i = z ∧ ∀ a : Fin n → Bool, LinearTest.Game.parity a = t → a i = false := by
  cases h with
  | pin p hp =>
    refine ⟨0,hp,?_⟩
    intro a h
    simp [LinearTest.Game.parity,Fin.sum_univ_succ] at h
    cases he : a 0 <;> simp_all
  | triple => contradiction

/-- Bob must answer zero on the pinned variable, independently of Alice's question. -/
theorem bob_pin (hs : score S = 1) (hfull : Function.Surjective G.draw)
    (shape : ∀ r, Shape ℓ z (G.port r) (G.rhs r)) (pin : ∃ r, G.arity r = 1)
    {r : Fin G.rows} {a : Answer G r} {b : Bool}
    (h : born S.state (S.alice r) (S.bob z) a b ≠ 0) : b = false := by
  obtain ⟨q,hq⟩ := pin
  obtain ⟨i,hi,hzero⟩ := pin_projection (shape q) hq
  obtain ⟨d,hd⟩ := change_alice S h q
  rw [← hi] at hd
  obtain ⟨hpar,hbit⟩ := accepted_on_support S hs hfull q i d b hd
  exact hbit.symm.trans (hzero d hpar)

/-- The entire raw support, including every pair outside the incidence relation. -/
theorem raw_support (hs : score S = 1) (hfull : Function.Surjective G.draw)
    (shape : ∀ r, Shape ℓ z (G.port r) (G.rhs r)) (pin : ∃ r, G.arity r = 1)
    (r : Fin G.rows) (u : Fin G.vars) (a : Answer G r) (b : Bool)
    (h : born S.state (S.alice r) (S.bob u) a b ≠ 0) :
    Valid z u (G.port r) (G.rhs r) a b := by
  refine ⟨?_,?_,?_,?_⟩
  · let i : Fin (G.arity r) := ⟨0,G.positive r⟩
    obtain ⟨c,hc⟩ := change_bob S h (G.port r i)
    exact (accepted_on_support S hs hfull r i a c hc).1
  · intro i hi
    obtain ⟨c,hc⟩ := change_bob S h (G.port r i)
    have he := (accepted_on_support S hs hfull r i a c hc).2
    rw [hi] at hc
    exact he.trans (bob_pin S hs hfull shape pin hc)
  · intro hu
    subst u
    exact bob_pin S hs hfull shape pin h
  · intro i hi
    subst u
    exact (accepted_on_support S hs hfull r i a b h).2

/-- The masked Born law agrees with the three-coin simulator for every test on
the joint output. The seed space and both local masks are fixed simultaneously
for all pairs of questions. -/
theorem exact_game (hs : score S = 1) (hfull : Function.Surjective G.draw)
    [Fintype H] (inj : Function.Injective ℓ) (hz : ℓ z = zeroLabel)
    (shape : ∀ r, Shape ℓ z (G.port r) (G.rhs r)) (pin : ∃ r, G.arity r = 1)
    (r : Fin G.rows) (u : Fin G.vars) (T : Answer G r → Bool → ℝ) :
    (𝔼 f : Form H, ∑ a, ∑ b, born S.state (S.alice r) (S.bob u) a b *
      T (fun i => a i ^^ f (ℓ (G.port r i))) (b ^^ f (ℓ u))) =
    𝔼 c : Coins, T (simulate z u (G.port r) (G.rhs r) c).1 (simulate z u (G.port r) (G.rhs r) c).2 :=
  exact_mixture inj hz (shape r) _ (born_total _ _ _) (raw_support S hs hfull shape pin r u) T

end PZK.Simulation
