import LinearTest.Chart
import Mathlib.GroupTheory.OrderOfElement
import LinearTest.Preservation

/-!
# Recovery after finite central translations have been obtained

This module concerns the final steps of Proposition D.2(ii), pp. 30–31.
It does not construct the expanding permutation components or their groups
of approximate centralizers. The estimates below count failed points, without
assuming that every indexed color has a small error individually.
-/

namespace LinearTest.ChartsRecovery

open Finset Matrix Chart
open scoped Classical Matrix

section Modular

variable {r s M : ℕ}

/-- Reduction modulo M of a chart matrix, as an additive homomorphism. -/
def reduced (M : ℕ) (v : Matrix (Fin r) (Fin s) ℤ) :
    (Fin r → ZMod M) →+ (Fin s → ZMod M) where
  toFun x := x ᵥ* redMat M v
  map_zero' := zero_vecMul _
  map_add' x y := add_vecMul _ x y

theorem split_mod (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ)
    (hs : w * v = 1) (y : Fin s → ZMod M) : reduced M v (reduced M w y) = y := by
  change (y ᵥ* redMat M w) ᵥ* redMat M v = y
  rw [vecMul_vecMul, ← red_mul, hs, redMat_one, vecMul_one]

/-- Every residue-kernel point lifts to a point in the integral kernel. -/
theorem kernel_lift [NeZero M] (v : Matrix (Fin r) (Fin s) ℤ)
    (w : Matrix (Fin s) (Fin r) ℤ) (hs : w * v = 1) (x : Fin r → ZMod M) :
    reduced M v x = 0 ↔ ∃ z : Fin r → ℤ, z ᵥ* v = 0 ∧ red M z = x := by
  constructor
  · intro hx
    change x ᵥ* redMat M v = 0 at hx
    let a : Fin r → ℤ := fun i => ((x i).val : ℤ)
    have ha : red M a = x := by
      funext i
      simp [red, a, ZMod.natCast_zmod_val]
    refine ⟨a - (a ᵥ* v) ᵥ* w, ?_, ?_⟩
    · rw [sub_vecMul, vecMul_vecMul (a ᵥ* v), hs, vecMul_one, sub_self]
    · have hz : red M ((a ᵥ* v) ᵥ* w) = 0 := by rw [red_vec, red_vec, ha, hx, zero_vecMul]
      have hsub (z : Fin r → ℤ) : red M (a - z) = red M a - red M z := by
        funext i
        simp [red]
      rw [hsub, hz, ha, sub_zero]
  · rintro ⟨z,hz,rfl⟩
    change red M z ᵥ* redMat M v = 0
    rw [← red_vec, hz, red_zero]

end Modular

variable {A X L I D : Type*} [Fintype A] [AddCommGroup A] [Fintype X]

/-- A marking by a finite abelian group factors through one common period.
We take the group order, which may be a multiple of the minimal exponent. -/
theorem common_period {r : ℕ} (ρ : (Fin r → ℤ) →+ A) :
    ∃ φ : (Fin r → ZMod (Fintype.card A)) →+ A,
      (∀ z, φ (red (Fintype.card A) z) = ρ z) ∧
      (Function.Surjective ρ → Function.Surjective φ) := by
  let M := Fintype.card A
  let e (i : Fin r) : ℤ →+ (Fin r → ℤ) :=
    { toFun := fun z j => if i = j then z else 0
      map_zero' := by ext; simp
      map_add' := by intro a b; funext j; by_cases h : i = j <;> simp [h] }
  let ξ (i : Fin r) := ρ.comp (e i)
  have hz (i : Fin r) : ξ i (M : ℤ) = 0 := by
    have h := (ξ i).map_nsmul (1 : ℤ) M
    simpa [M] using h
  let u (i : Fin r) := ZMod.lift M ⟨ξ i, hz i⟩
  let φ : (Fin r → ZMod M) →+ A :=
    { toFun := fun x => ∑ i, u i (x i)
      map_zero' := by simp
      map_add' := by intro a b; simp [sum_add_distrib] }
  have he (z : Fin r → ℤ) : φ (red M z) = ρ z := by
    have hs : ∑ i, e i (z i) = z := by
      funext j
      simp [Finset.sum_apply, e]
    calc
      _ = ∑ i, ρ (e i (z i)) := by
        change ∑ i, u i (red M z i) = _
        apply sum_congr rfl
        intro i _
        exact ZMod.lift_coe M ⟨ξ i, hz i⟩ (z i)
      _ = ρ z := by rw [← map_sum, hs]
  refine ⟨φ,he,?_⟩
  intro h a
  obtain ⟨z,rfl⟩ := h a
  exact ⟨red M z, he z⟩

/-- Transfer D.1 from the component partition to a color approximated by a
function of the part label. This allows an individual error D for each color. -/
theorem color_stability (u : A → Equiv.Perm X) (P : X → I) (F : A → I → I)
    (B : Finset A) (π : X → L) (q : I → L) {E D : ℕ}
    (hm : ∀ a b, failures (fun x => u (a + b) x = u a (u b x)) ≤ E)
    (hp : ∀ a, failures (fun x => P (u a x) = F a (P x)) ≤ E)
    (hb : ∀ b ∈ B, failures (fun x => P (u b x) = P x) ≤ E)
    (hq : failures (fun x => π x = q (P x)) ≤ D)
    {k : A} (hk : k ∈ AddSubgroup.closure (B : Set A)) :
    failures (fun x => π (u k x) = π x) ≤ (129 + 33 * B.card) * E + 2 * D := by
  have hP := Preservation.uniform_preservation u P F hm hp B hb hk
  have hq' : failures (fun x => π (u k x) = q (P (u k x))) ≤ D :=
    (failures_equiv (u k) (fun y => π y = q (P y))).le.trans hq
  rw [two_mul]
  refine le_trans (failures_mono ?_) ((failures_and _ _).trans
    (Nat.add_le_add hP ((failures_and _ _).trans (Nat.add_le_add hq' hq))))
  rintro x ⟨hpart,hfirst,hlast⟩
  exact hfirst.trans ((congrArg q hpart).trans hlast.symm)

section Rounding

variable [AddCommGroup D]

/-- One section offset chosen by averaging suffices. The variable y is
uniform on the whole domain, so y - s(v y) is a kernel shift. -/
theorem round_fibers (v : A →+ D) (s : D →+ A) (hs : ∀ z, v (s z) = z)
    (T : X → A → L) {E : ℕ}
    (h : ∀ c, v c = 0 →
      failures (fun p : X × A => T p.1 (p.2 + c) = T p.1 p.2) ≤ E) :
    ∃ f : X → D → L,
      failures (fun p : X × A => T p.1 p.2 = f p.1 (v p.2)) ≤ E := by
  let R (y : A) (p : X × A) := T p.1 p.2 = T p.1 (s (v p.2) + (y - s (v y)))
  let S (z : A) (p : X × A) := T p.1 (p.2 + (z - s (v z))) = T p.1 p.2
  have hb (z : A) : failures (S z) ≤ E := h _ (by rw [map_sub, hs, sub_self])
  have he (p : X × A) : failures (fun y => R y p) = failures (fun z => S z p) := by
    rw [← failures_equiv (Equiv.addLeft p.2) (fun z => R z p)]
    apply congrArg failures
    funext z
    apply propext
    change T p.1 p.2 = T p.1 (s (v p.2) + (p.2 + z - s (v (p.2 + z)))) ↔ _
    simp only [S, map_add]
    rw [show s (v p.2) + (p.2 + z - (s (v p.2) + s (v z))) =
      p.2 + (z - s (v z)) by abel, eq_comm]
  have hsum : ∑ y, failures (R y) = ∑ z, failures (S z) := by
    have hrev := congrArg (fun U : X × A → ℕ => ∑ p, U p) (funext he)
    simp only [failures, card_filter] at hrev ⊢
    rw [sum_comm, hrev, sum_comm]
  have hle : ∑ y, failures (R y) ≤ ∑ _z : A, E := hsum.le.trans (sum_le_sum (fun z _ => hb z))
  obtain ⟨y,_,hy⟩ := exists_le_of_sum_le univ_nonempty hle
  exact ⟨fun x b => T x (s b + (y - s (v y))), hy⟩

theorem round_color (u : A → Equiv.Perm X) (π : X → L)
    (v : A →+ D) (s : D →+ A) (hs : ∀ z, v (s z) = z) {E H : ℕ}
    (hm : ∀ a b, failures (fun x => u (a + b) x = u a (u b x)) ≤ E)
    (hp : ∀ c, v c = 0 → failures (fun x => π (u c x) = π x) ≤ H) :
    ∃ f : X → D → L, failures (fun p : X × A => π (u p.2 p.1) = f p.1 (v p.2)) ≤
      Fintype.card A * (E + H) := by
  apply round_fibers v s hs (fun x a => π (u a x))
  intro c hc
  rw [failures_prod]
  have hb (a : A) : failures (fun x => π (u (a+c) x) = π (u a x)) ≤ E + H := by
    have h₁ : failures (fun x => π (u c (u a x)) = π (u a x)) ≤ H :=
      (failures_equiv (u a) (fun x => π (u c x) = π x)).le.trans (hp c hc)
    rw [add_comm a c]
    refine le_trans (failures_mono ?_) ((failures_and _ _).trans (Nat.add_le_add (hm c a) h₁))
    exact fun _ hx => (congrArg π hx.1).trans hx.2
  have he : ∑ x, failures (fun a => π (u (a+c) x) = π (u a x)) =
      ∑ a, failures (fun x => π (u (a+c) x) = π (u a x)) := by
    simp only [failures, card_filter]
    rw [sum_comm]
  refine he.le.trans ?_
  simpa [Nat.nsmul_eq_mul] using
    (sum_le_sum (s := (univ : Finset A)) (fun a _ => hb a))

end Rounding


section Queries

variable {J Ω : Type*} [Fintype J] [Fintype Ω]

private theorem union_bound (T : J → X → Prop) :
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
private theorem across_roots (Q : X × A → Prop) {N : ℕ}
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
theorem common_tables [Nonempty X] (u : A → Equiv.Perm X) (π : I → X → L)
    (v : ∀ i, A →+ W i) (s : ∀ i, W i →+ A)
    (hs : ∀ i z, v i (s i z) = z)
    (name : Ω → J → I) (off : Ω → J → A) (T : Ω → (J → L) → Prop)
    {E : ℕ} (H : I → ℕ) (N : Ω → ℕ)
    (hm : ∀ a b, failures (fun x => u (a+b) x = u a (u b x)) ≤ E)
    (hp : ∀ i c, v i c = 0 → failures (fun x => π i (u c x) = π i x) ≤ H i)
    (ht : ∀ ω, failures (fun x => T ω (fun j => π (name ω j) (u (off ω j) x))) ≤ N ω) :
    ∃ f : ∀ i, W i → L,
      (∑ ω, failures (fun a => T ω (fun j =>
        f (name ω j) (v (name ω j) (a + off ω j))))) * Fintype.card X ≤
      Fintype.card A * ∑ ω, (N ω + ∑ j, (2 * E + H (name ω j))) := by
  choose F hF using fun i => round_color u (π i) (v i) (s i) (hs i) hm (hp i)
  let R (ω : Ω) (j : J) (p : X × A) :=
    π (name ω j) (u (off ω j) (u p.2 p.1)) = F (name ω j) p.1 (v (name ω j) (p.2 + off ω j))
  have hR (ω : Ω) (j : J) :
      failures (R ω j) ≤ Fintype.card A * (2 * E + H (name ω j)) := by
    let b := off ω j
    let i := name ω j
    have h₁ : failures (fun p : X × A => u (p.2 + b) p.1 = u b (u p.2 p.1)) ≤
        Fintype.card A * E := by
      apply across_roots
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
      apply across_roots
      intro a
      exact (failures_equiv (u a) (fun x => T ω (fun j => π (name ω j) (u (off ω j) x)))).le.trans
        (ht ω)
    have hQ := (union_bound (R ω)).trans (sum_le_sum (s := univ) (fun j _ => hR ω j))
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
theorem recover [Nonempty X] {r : ℕ} (ρ : (Fin r → ℤ) →+ A)
    (u : A → Equiv.Perm X) (π : I → X → L)
    (width : I → ℕ)
    (v : ∀ i, Matrix (Fin r) (Fin (width i)) ℤ)
    (w : ∀ i, Matrix (Fin (width i)) (Fin r) ℤ)
    (hs : ∀ i, w i * v i = 1)
    (P : I → X → D) (F : I → A → D → D) (q : I → D → L) (B : I → Finset A)
    (hker : ∀ i z, z ᵥ* v i = 0 → ρ z ∈ AddSubgroup.closure (B i : Set A))
    (name : Ω → J → I) (off : Ω → J → Fin r → ℤ) (T : Ω → (J → L) → Prop)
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
  refine common_tables (E := E) (fun a => u (φ a)) π (fun i => reduced M (v i))
    (fun i => reduced M (w i)) (fun i => split_mod (v i) (w i) (hs i))
    name (fun ω j => red M (off ω j)) T H N ?_ ?_ ?_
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
