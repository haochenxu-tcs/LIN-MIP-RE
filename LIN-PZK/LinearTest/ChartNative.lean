import LinearTest.ChartNormalize

/-! # Quantitative finite common-period recovery for joint native tests

The edited arrows may discard vertices, and the cuts of a color need not
be small individually. Repetition in the tape is charged with multiplicity. -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Finset Equiv Hamming ExpanderMass Decomp Chart
open scoped Classical BigOperators Matrix

variable {X S Ω I A L : Type} [Fintype X] [Fintype S] [Fintype Ω] [Nonempty X]
    [AddCommGroup A] [Fintype A] [Fintype L] [Nonempty L] {r : ℕ}
    (ρ : (Fin r → ℤ) →+ A) (u : A → Perm X) (π : I → X → L)
    (width : I → ℕ) (v : ∀ i, Matrix (Fin r) (Fin (width i)) ℤ)
    (w : ∀ i, Matrix (Fin (width i)) (Fin r) ℤ)
    (σ τ : I → S → Perm X) (K : I → Finset (Set X))
    (arity : Ω → ℕ) (name : ∀ ω, Fin (arity ω) → I)
    (off : ∀ ω, Fin (arity ω) → Fin r → ℤ) (Z : ∀ ω, Fin (arity ω) → Perm X)
    (T : ∀ ω, (Fin (arity ω) → L) → Prop)

def torusLoss (M : ℕ) [NeZero M] (f : ∀ i, (Fin (width i) → ZMod M) → L) : ℝ :=
  𝔼 ω, rate (fun a : Fin r → ZMod M => T ω (fun j =>
    f (name ω j) (reduced M (v (name ω j)) (a + red M (off ω j)))))

def charge (h ε : ℝ) : ℝ :=
  𝔼 ω, ∑ j, (d (u (ρ (off ω j))) (Z ω j) +
      rounding r h ε (Component.cuts (σ (name ω j)) (π (name ω j))))

omit [Nonempty X] [Fintype A] [Fintype L] [Nonempty L] in
theorem charge_nn {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) :
    0 ≤ charge ρ u π σ arity name off Z h ε :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (invariant.nonneg _ _) (rounding_nn r hh hε (cuts_nn _ _))

theorem native_rate {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (hs : ∀ i, w i * v i = 1)
    (dec : ∀ i, Result (σ i) h (K i) (τ i)) (he : ∀ i, price (σ i) (K i) (τ i) ≤ ε)
    (hm : ∀ a b, d (u (a+b)) (u a * u b) ≤ ε)
    (hc : ∀ i a, defect (σ i) (u a) ≤ ε)
    (hk : ∀ i j, rate (fun x => part (K i) (u (ρ (kernelProj (v i) (w i) (axis j))) x) = part (K i) x) ≤ 2*ε) :
    ∃ f : ∀ i, (Fin (width i) → ZMod (Fintype.card A)) → L,
      torusLoss width v arity name off T (Fintype.card A) f ≤
      (𝔼 ω, rate (fun x => T ω (fun j => π (name ω j) (Z ω j x)))) +
        charge ρ u π σ arity name off Z h ε := by
  choose F hF hB using fun i => control_rate (dec i) hh u ρ (v i) (w i) (he i) (hc i) (hk i)
  choose q hq using fun i => modal (dec i) hh (π i)
  let E := ⌊base h ε * Fintype.card X⌋₊
  let D i := ⌊((Component.cuts (σ i) (π i) + ε)/h) * Fintype.card X⌋₊
  let N ω := failures (fun x => T ω (fun j => π (name ω j) (u (ρ (off ω j)) x)))
  have h0 : 0 ≤ 3*ε/h := by positivity
  have h1 : ∀ a b, failures (fun x => u (a+b) x = u a (u b x)) ≤ E := by
    intro a b
    apply count_le (e := base h ε)
    change rate (fun x => u (a+b) x = (u a * u b) x) ≤ _
    rw [rate_d,base]
    linarith only [hm a b,h0,hε]
  have hz := variable_recover ρ u π width v w hs (fun i => part (K i)) F q
    (fun i => basisLabels ρ (v i) (w i)) (fun i => kernel_labels ρ (v i) (w i))
    arity name off T D N h1
    (fun i a => count_le ((hF i a).trans (le_add_of_nonneg_left (by positivity : 0 ≤ 2*ε))))
    (fun i b hb => count_le ((hB i b hb).trans (le_add_of_nonneg_right h0)))
    (fun i => count_le ((hq i).trans (div_le_div_of_nonneg_right (add_le_add le_rfl (he i)) hh.le)))
    (fun _ => le_rfl)
  obtain ⟨f,hf⟩ := hz
  refine ⟨f,(normalize (X := X) _ _ hf).trans ?_⟩
  unfold charge
  rw [← expect_add_distrib]
  refine expect_le_expect fun ω _ => ?_
  rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div,sum_add_distrib]
  rw [← add_assoc]
  refine add_le_add (transfer (T ω) (fun j => π (name ω j))
    (fun j => u (ρ (off ω j))) (Z ω)) ?_
  exact sum_le_sum fun j _ => floors (card_basisLabels ρ (v (name ω j)) (w (name ω j)))
    Fintype.card_pos hh hε (cuts_nn _ _)

theorem native {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    (hs : ∀ i, w i * v i = 1)
    (dec : ∀ i, Result (σ i) h (K i) (τ i)) (he : ∀ i, price (σ i) (K i) (τ i) ≤ ε)
    (hm : ∀ a b, d (u (a+b)) (u a * u b) ≤ ε)
    (hc : ∀ i a, defect (σ i) (u a) ≤ ε)
    (hk : ∀ i j, ∃ k, d (u (ρ (kernelProj (v i) (w i) (axis j)))) (σ i k) ≤ ε) :
    ∃ f : ∀ i, (Fin (width i) → ZMod (Fintype.card A)) → L,
      torusLoss width v arity name off T (Fintype.card A) f ≤
      (𝔼 ω, rate (fun x => T ω (fun j => π (name ω j) (Z ω j x)))) +
        charge ρ u π σ arity name off Z h ε := by
  refine native_rate ρ u π width v w σ τ K arity name off Z T hh hε hs dec he hm hc ?_
  intro i j
  obtain ⟨k,hk'⟩ := hk i j
  exact (part_kernel (dec i) _ k).trans ((add_le_add hk' (he i)).trans_eq (two_mul _).symm)

end LinearTest.ChartsRecovery
