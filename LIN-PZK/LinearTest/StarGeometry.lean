import LinearTest.StarRestriction
import LinearTest.RepairResult

/-! # Threshold and invariant restriction from original mixed-star coordinates

The same labels on a row side force equal y-coordinates. On a line side
they force equal x-coordinates. These two necessities suffice to bound
the mass of one incident panel. No regularity of the punctured link or
lower bound on a global spectral gap is assumed.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter Star
open scoped BigOperators Classical Topology

section Original
variable {F V E : Type} [Fintype F] (G : Corners F V E) (x : V)
    (m p : ℕ) [Fact p.Prime]

def Geometry : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U)
    (C : G.Original x p U), p ≤ Fintype.card U ∧ Fintype.card U ≤ p^m ∧
    (∀ w z, G.edge (C.index (true,w)) = G.edge (C.index (true,z)) → w.2.1 = z.2.1) ∧
    (∀ w z, G.edge (C.index (false,w)) = G.edge (C.index (false,z)) → w.1 = z.1)

variable {G x m p}

theorem Geometry.original (h : G.Geometry x m p) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U),
      Nonempty (G.Original x p U) := by
  obtain ⟨U,a,b,c,C,_⟩ := h
  exact ⟨U,a,b,c,⟨C⟩⟩

theorem Geometry.degree (h : G.Geometry x m p) :
    (G.star x).card ≤ 2 * (p^m * (p * p^m)) := by
  obtain ⟨U,a,b,c,C,_,hU,_⟩ := h
  have he := (Fintype.card_congr C.index).symm
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,ZMod.card] at he
  rw [he]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hU (Nat.mul_le_mul_left _ hU))

omit [Fact p.Prime] in
private theorem rare {Ω I : Type} [Fintype Ω] [Nonempty Ω] (label : Ω → E) (key : Ω → I)
    (e : E) (h : ∀ w z, label w = label z → key w = key z) {c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ t, (𝔼 w, ind (key w = t)) ≤ c) :
    (𝔼 w, ind (label w = e)) ≤ c := by
  by_cases he : ∃ w, label w = e
  · obtain ⟨w,rfl⟩ := he
    exact le_trans (expect_le_expect fun z _ => ind_mono (h z w)) (hk _)
  push_neg at he
  simpa [ind,he] using hc

theorem Geometry.cap (h : G.Geometry x m p) (e : E) : G.rate {e} x ≤ 1/(p:ℝ) := by
  obtain ⟨U,a,b,c,C,hl,_,hr,hs⟩ := h
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have r (y : ZMod p) : (𝔼 w : Star.W U p, ind (w.2.1 = y)) ≤ 1/(p:ℝ) := by
    rw [← univ_product_univ,expect_product]
    simp only [expect_const univ_nonempty]
    rw [← univ_product_univ,expect_product]
    simp only [expect_const univ_nonempty,Fintype.expect_eq_sum_div_card]
    have hs' : (∑ z : ZMod p, ind (z = y)) = 1 := by
      rw [sum_eq_single y (fun z _ h => by simp [ind,h]) (by simp)]
      simp [ind]
    rw [hs',ZMod.card]
  have s (u : U) : (𝔼 w : Star.W U p, ind (w.1 = u)) ≤ 1/(p:ℝ) := by
    rw [← univ_product_univ,expect_product]
    simp only [expect_const univ_nonempty,Fintype.expect_eq_sum_div_card]
    simpa [ind] using one_div_le_one_div_of_le h₀
      (show (p:ℝ) ≤ Fintype.card U by exact_mod_cast hl)
  have h₁ := rare (fun w => G.edge (C.index (true,w))) (fun w => w.2.1)
    e hr (by positivity : 0 ≤ 1/(p:ℝ)) r
  have h₂ := rare (fun w => G.edge (C.index (false,w))) (fun w => w.1)
    e hs (by positivity : 0 ≤ 1/(p:ℝ)) s
  rw [rate,C.average]
  simp only [Original.read,Set.mem_singleton_iff]
  linarith only [h₁,h₂]

end Original

variable {F V E A : ℕ → Type} [∀ n, Fintype (F n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (E n)] [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    [∀ n, MulAction (A n) (F n)] [∀ n, MulAction (A n) (V n)] [∀ n, MulAction (A n) (E n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q p m : ℕ} {v e : ℝ}

/-- The parameter condition is exactly that of Flags.retained, obtained
uniformly in q by Flags.threshold. -/
theorem geometric_pruning [Fact p.Prime] (hq : 0 < q)
    (hs : Flags.Sufficient m p v e)
    (hmask : Tendsto (fun n => (G n).error) atTop (𝓝 0))
    (hm : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Nonempty (MomentModel G U q (1 / Real.sqrt p)))
    (hc : ∀ n x, (G n).Geometry x m p)
    (ha : ∀ n, (G n).Action (A n)) :
    StableRestriction G A v e := by
  have hf := hs.2.2.2.1
  exact from_limits G hq hf.1 hf.2.1 hmask hm (fun n x => (hc n x).original)
    ha (fun n x => (hc n x).degree) (fun n i => (hc n _).cap _)

end LinearTest.Pruning.Corners
