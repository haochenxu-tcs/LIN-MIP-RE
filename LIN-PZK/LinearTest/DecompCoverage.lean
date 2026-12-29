import LinearTest.DecompPadding

/-! # Size-biased rank weights and the mixture point law in P §5
The positive-signal vertices are a disjoint sum over ranks and
components in each rank. Every component has one copy for each pair
of an original vertex and a frame. The frame count can vary by rank.
-/
noncomputable section
namespace LinearTest.BitGame.Padding
open Equiv Finset
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {C : I → Type} [∀ i, Fintype (C i)]
    (V : ∀ i, C i → Type) [∀ i c, Fintype (V i c)]
    (L : I → Type) [∀ i, Fintype (L i)]

abbrev Vertex := Σ i, Sigma (V i)
abbrev Chart (i : I) := Sigma (V i) × L i

def mass (i : I) : ℝ := (Fintype.card (Sigma (V i)) : ℝ) / Fintype.card (Vertex V)

theorem mass_nn (i : I) : 0 ≤ mass V i := by unfold mass; positivity

theorem mass_total [Nonempty (Vertex V)] : ∑ i, mass V i = 1 := by
  unfold mass
  rw [← sum_div,← Nat.cast_sum,← Fintype.card_sigma]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem chart_sum {K : Type} [Fintype K] (W : K → Type) [∀ k, Fintype (W k)]
    [∀ k, Nonempty (W k)] (R : Type) [Fintype R] [Nonempty R]
    (f : Sigma W → ℝ) (g : Sigma W × R → ℝ)
    (h : ∀ x : Sigma W × R,
      Fintype.card (W x.1.1) * g x ≤ 4 * ∑ v : W x.1.1, f ⟨x.1.1,v⟩) :
    (Fintype.card (Sigma W) : ℝ) * (𝔼 x, g x) ≤ 4 * ∑ z, f z := by
  by_cases hK : Nonempty K
  · letI : Nonempty (Sigma W) := ⟨⟨Classical.choice hK,Classical.arbitrary _⟩⟩
    have hn : 0 < (Fintype.card (Sigma W) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hr : 0 < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hid (r : ℝ) : (Fintype.card (Sigma W) : ℝ) *
        (r / (Fintype.card (Sigma W) * (Fintype.card R : ℝ))) = r / Fintype.card R := by field_simp; ring
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Nat.cast_mul,hid,div_le_iff₀ hr,Fintype.sum_prod_type,
      Fintype.sum_sigma,Fintype.sum_sigma f,mul_sum,sum_mul]
    refine sum_le_sum fun k _ => ?_
    let t : ℝ := 4 * ∑ v : W k, f ⟨k,v⟩
    have hv : 0 < (Fintype.card (W k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hb (v : W k) (r : R) : g (⟨k,v⟩,r) ≤ t / (Fintype.card (W k) : ℝ) := by
      rw [le_div_iff₀ hv,mul_comm]
      exact h (⟨k,v⟩,r)
    apply le_trans (sum_le_sum (s := univ) (fun v _ =>
      sum_le_sum (s := univ) (fun r _ => hb v r)))
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change _ ≤ t * Fintype.card R
    field_simp
    rw [mul_comm]
  · letI : IsEmpty K := not_nonempty_iff.mp hK
    simp [Fintype.sum_sigma]

variable [∀ i c, Nonempty (V i c)] [∀ i, Nonempty (L i)]
    {Q Ω : Type} [Fintype Q] [Fintype Ω]
    (e : Vertex V ↪ Ω)
    {B : I → Type} [∀ i, CommGroup (B i)] {p : ℕ} [Fact p.Prime]
    (D : ∀ i, Chart V L i → Patch Ω (B i) p)
    (P : ∀ i x, Padding (V i x.1.1) Q (D i x).size)

def linked (i : I) (x : Chart V L i) : Patch Ω (B i) p :=
  { D i x with
    link := fun j => e ⟨i,x.1.1,(P i x).project j⟩ }

theorem domination (f : Ω → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ i, mass V i * (𝔼 x, 𝔼 j, f ((linked V L e D P i x).link j))) ≤
      (4 * ∑ z, f z) / Fintype.card (Vertex V) := by
  let G := fun i x => 𝔼 j, f ((linked V L e D P i x).link j)
  have hs (i) : (Fintype.card (Sigma (V i)) : ℝ) * (𝔼 x, G i x) ≤
      4 * ∑ z : Sigma (V i), f (e ⟨i,z⟩) :=
    chart_sum (V i) (L i) (fun z => f (e ⟨i,z⟩)) (G i) fun x =>
      (P i x).mean_le (fun v => f (e ⟨i,x.1.1,v⟩)) (fun _ => hf _)
  unfold mass
  simp only [div_mul_eq_mul_div,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans (sum_le_sum (s := univ) (fun i _ => hs i))
  have ht := injection_sum e f hf
  rw [Fintype.sum_sigma] at ht
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)


theorem point_bound [DecidableEq Ω] (z : Ω) :
    (∑ i, mass V i * (𝔼 x, 𝔼 j, if (linked V L e D P i x).link j = z then (1:ℝ) else 0)) ≤
      4 / Fintype.card (Vertex V) := by
  simpa only [sum_ite_eq',mem_univ,if_true,mul_one] using
    domination V L e D P (fun y => if y = z then (1:ℝ) else 0)
      (fun _ => by dsimp only; split <;> norm_num)

section Coverage
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    (u : Vertex V ↪ Atom.Pt r)
    (T : ∀ i, Chart V L i → Patch (Atom.Pt r) (B i) p)
    (W : ∀ i x, Padding (V i x.1.1) Q (T i x).size)

theorem coverage {a : ℝ} (ha : 0 < a)
    (hs : a * Fintype.card (Atom.Pt r) ≤ (Fintype.card (Vertex V) : ℝ)) :
    MixtureCoverage (mass V) (linked V L u T W) (4/a) := by
  intro z
  letI : Nonempty (Atom.Pt r) := ⟨z⟩
  refine (point_bound V L u T W z).trans ?_
  rw [div_div]
  exact div_le_div_of_nonneg_left (by norm_num)
    (mul_pos ha (Nat.cast_pos.mpr Fintype.card_pos)) hs

end Coverage
end LinearTest.BitGame.Padding
