import LinearTest.ChartsRecovery

/-! # Common tables with a different set of slots for each random tape -/
namespace LinearTest.ChartsRecovery
open Finset Matrix Chart
open scoped Classical Matrix
variable {A X L I D : Type*} [Fintype A] [AddCommGroup A] [Fintype X]
section Queries

variable {J Ω : Type*} [Fintype J] [Fintype Ω]

theorem union_tape (T : J → X → Prop) :
    failures (fun x => ∀ j, T j x) ≤ ∑ j, failures (T j) := by
  suffices ∀ B : Finset J, failures (fun x => ∀ j ∈ B, T j x) ≤ ∑ j ∈ B, failures (T j) by
    simpa using this univ
  intro B
  induction B using Finset.induction_on with
  | empty => simp [failures]
  | @insert j B hj ih =>
    simp only [forall_mem_insert, sum_insert hj]
    exact (failures_and _ _).trans (Nat.add_le_add le_rfl ih)

omit [AddCommGroup A] in
private theorem all_roots (Q : X × A → Prop) {N : ℕ}
    (h : ∀ a, failures (fun x => Q (x,a)) ≤ N) :
    failures Q ≤ Fintype.card A * N := by
  have he : failures Q = ∑ a, failures (fun x => Q (x,a)) := by
    rw [failures_prod]
    simp only [failures, card_filter]
    rw [sum_comm]
  refine he.le.trans ?_
  simpa [Nat.nsmul_eq_mul] using (sum_le_sum (s := univ) (fun a _ => h a))

variable {W : I → Type*} [∀ i, AddCommGroup (W i)]

/-- A joint test law is given by a uniform tape ω. Its address and offset
functions need not be independent. Different tape values may repeat the same
test and the same names. The estimate sums the *actual* queried errors.

Choose A to be the common torus (Z/M)^r and v,s to be the maps from split_mod.
Here u is already pulled back along the marking into the translation labels.
E bounds multiplication errors and H i bounds invariance under the full kernel
of chart i. Native tests are expressed using u at the fixed offsets. -/
theorem variable_tables [Nonempty X] (u : A → Equiv.Perm X) (π : I → X → L)
    (v : ∀ i, A →+ W i) (s : ∀ i, W i →+ A)
    (hs : ∀ i z, v i (s i z) = z)
    (arity : Ω → ℕ) (name : ∀ ω, Fin (arity ω) → I) (off : ∀ ω, Fin (arity ω) → A) (T : ∀ ω, (Fin (arity ω) → L) → Prop)
    {E : ℕ} (H : I → ℕ) (N : Ω → ℕ)
    (hm : ∀ a b, failures (fun x => u (a+b) x = u a (u b x)) ≤ E)
    (hp : ∀ i c, v i c = 0 → failures (fun x => π i (u c x) = π i x) ≤ H i)
    (ht : ∀ ω, failures (fun x => T ω (fun j => π (name ω j) (u (off ω j) x))) ≤ N ω) :
    ∃ f : ∀ i, W i → L,
      (∑ ω, failures (fun a => T ω (fun j =>
        f (name ω j) (v (name ω j) (a + off ω j))))) * Fintype.card X ≤
      Fintype.card A * ∑ ω, (N ω + ∑ j, (2 * E + H (name ω j))) := by
  choose F hF using fun i => round_color u (π i) (v i) (s i) (hs i) hm (hp i)
  let R (ω : Ω) (j : Fin (arity ω)) (p : X × A) :=
    π (name ω j) (u (off ω j) (u p.2 p.1)) = F (name ω j) p.1 (v (name ω j) (p.2 + off ω j))
  have hR (ω : Ω) (j : Fin (arity ω)) :
      failures (R ω j) ≤ Fintype.card A * (2 * E + H (name ω j)) := by
    let b := off ω j
    let i := name ω j
    have h₁ : failures (fun p : X × A => u (p.2 + b) p.1 = u b (u p.2 p.1)) ≤
        Fintype.card A * E := by
      apply all_roots
      intro a
      change failures (fun x => u (a+b) x = u b (u a x)) ≤ E
      rw [add_comm a b]
      exact hm b a
    have h₂ : failures (fun p : X × A =>
        π i (u (p.2+b) p.1) = F i p.1 (v i (p.2+b))) ≤ Fintype.card A * (E + H i) :=
      (failures_equiv (Equiv.prodCongr (Equiv.refl X) (Equiv.addRight b))
        (fun p => π i (u p.2 p.1) = F i p.1 (v i p.2))).le.trans (hF i)
    have hb := (failures_and _ _).trans (Nat.add_le_add h₁ h₂)
    refine le_trans (failures_mono ?_) (hb.trans ?_)
    · exact fun p h => (congrArg (π i) h.1.symm).trans h.2
    · change _ ≤ Fintype.card A * (2 * E + H i)
      ring_nf
      exact le_rfl
  let S (ω : Ω) (p : X × A) :=
    T ω (fun j => π (name ω j) (u (off ω j) (u p.2 p.1)))
  let U (ω : Ω) (p : X × A) :=
    T ω (fun j => F (name ω j) p.1 (v (name ω j) (p.2 + off ω j)))
  have hU (ω : Ω) :
      failures (U ω) ≤ Fintype.card A * (N ω + ∑ j, (2 * E + H (name ω j))) := by
    have hS : failures (S ω) ≤ Fintype.card A * N ω := by
      apply all_roots
      intro a
      exact (failures_equiv (u a) (fun x => T ω (fun j => π (name ω j) (u (off ω j) x)))).le.trans
        (ht ω)
    have hQ := (union_tape (R ω)).trans (sum_le_sum (s := univ) (fun j _ => hR ω j))
    rw [← mul_sum] at hQ
    rw [mul_add]
    refine le_trans (failures_mono ?_) ((failures_and _ _).trans (Nat.add_le_add hS hQ))
    rintro p ⟨hs',hr⟩
    exact (congrArg (T ω) (funext hr)).mp hs'
  let K := ∑ ω, (N ω + ∑ j, (2 * E + H (name ω j)))
  let Lx (x : X) := ∑ ω, failures (fun a => U ω (x,a))
  have hsum : ∑ x, Lx x ≤ Fintype.card A * K := by
    unfold Lx K
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun ω _ => (failures_prod (U ω)).symm.le.trans (hU ω)
  have hav : ∑ x, Lx x * Fintype.card X ≤ ∑ _x : X, Fintype.card A * K := by
    rw [← sum_mul, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_comm (Fintype.card X)]
    exact Nat.mul_le_mul_right _ hsum
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty hav
  exact ⟨fun i => F i x, hx⟩

/-- The last stages of D.2(ii) together, starting with a finite translation
marking ρ and the approximate component partitions P. The hypothesis hker
says that the designated basis labels generate the image of each integral
kernel. The labels and partitions can vary with the chart. All tables use
the single period |A|. No hypothesis on the sizes of the query alphabets
or on independence of the offsets is needed. -/
theorem variable_recover [Nonempty X] {r : ℕ} (ρ : (Fin r → ℤ) →+ A)
    (u : A → Equiv.Perm X) (π : I → X → L)
    (width : I → ℕ)
    (v : ∀ i, Matrix (Fin r) (Fin (width i)) ℤ)
    (w : ∀ i, Matrix (Fin (width i)) (Fin r) ℤ)
    (hs : ∀ i, w i * v i = 1)
    (P : I → X → D) (F : I → A → D → D) (q : I → D → L) (B : I → Finset A)
    (hker : ∀ i z, z ᵥ* v i = 0 → ρ z ∈ AddSubgroup.closure (B i : Set A))
    (arity : Ω → ℕ) (name : ∀ ω, Fin (arity ω) → I) (off : ∀ ω, Fin (arity ω) → Fin r → ℤ) (T : ∀ ω, (Fin (arity ω) → L) → Prop)
    {E : ℕ} (err : I → ℕ) (N : Ω → ℕ)
    (hm : ∀ a b, failures (fun x => u (a+b) x = u a (u b x)) ≤ E)
    (hp : ∀ i a, failures (fun x => P i (u a x) = F i a (P i x)) ≤ E)
    (hb : ∀ i b, b ∈ B i → failures (fun x => P i (u b x) = P i x) ≤ E)
    (hq : ∀ i, failures (fun x => π i x = q i (P i x)) ≤ err i)
    (ht : ∀ ω, failures (fun x => T ω (fun j => π (name ω j) (u (ρ (off ω j)) x))) ≤ N ω) :
    let M := Fintype.card A
    let H := fun i => (129 + 33 * (B i).card) * E + 2 * err i
    ∃ f : ∀ i, (Fin (width i) → ZMod M) → L,
      (∑ ω, failures (fun a : Fin r → ZMod M => T ω (fun j =>
        f (name ω j) (reduced M (v (name ω j)) (a + red M (off ω j)))))) * Fintype.card X ≤
      Fintype.card (Fin r → ZMod M) * ∑ ω, (N ω + ∑ j, (2 * E + H (name ω j))) := by
  intro M H
  haveI : NeZero M := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨φ,hφ,_⟩ := common_period ρ
  refine variable_tables (E := E) (fun a => u (φ a)) π (fun i => reduced M (v i))
    (fun i => reduced M (w i)) (fun i => split_mod (v i) (w i) (hs i))
    arity name (fun ω j => red M (off ω j)) T H N ?_ ?_ ?_
  · intro a b
    simp only [map_add]
    exact hm _ _
  · intro i c hc
    obtain ⟨z,hz,rfl⟩ := (kernel_lift (v i) (w i) (hs i) c).mp hc
    simp only [hφ]
    exact color_stability u (P i) (F i) (B i) (π i) (q i)
      hm (hp i) (hb i) (hq i) (hker i z hz)
  · intro ω
    simp only [M, hφ]
    exact ht ω

end Queries
end LinearTest.ChartsRecovery
