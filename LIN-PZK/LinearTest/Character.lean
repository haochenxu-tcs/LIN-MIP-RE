import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic

/-!
# Simultaneous character selection for the field tests

The local algebra in §§2.1 and 5 of *Testing finite arithmetic tables with parity rows*.
A mask is a list of group labels and bits. No distinctness is required. We work over
a field with 2 nonzero and write the group multiplicatively. The representation `ρ`
can have any dimension. Splitting its cyclic module one element at a time avoids
assuming a decomposition theorem.
-/

namespace LinearTest.Character

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Masks

variable {G : Type*} [Group G]

/-- `false` denotes 0, `true` denotes 1. -/
def sign (K : Type*) [Field K] (b : Bool) : K := if b then -1 else 1

/-- A product of the factors in (2.2), with the head factor acting last. -/
def mask (ρ : G →* Module.End K V) : List (G × Bool) → Module.End K V
  | [] => 1
  | (a,b) :: t =>
      ((2 : K)⁻¹ • ((1 : Module.End K V) + sign K b • ρ a)) * mask ρ t

/-- Evaluation of the same product on a field-valued character. -/
def value (χ : G →* K) : List (G × Bool) → K
  | [] => 1
  | (a,b) :: t => (2 : K)⁻¹ * (1 + sign K b * χ a) * value χ t

theorem mask_cons (ρ : G →* Module.End K V) (a : G) (b : Bool)
    (t : List (G × Bool)) (y : V) :
    mask ρ ((a,b) :: t) y = (2 : K)⁻¹ • (mask ρ t y + sign K b • ρ a (mask ρ t y)) :=
  rfl

end Masks

variable {G : Type*} [CommGroup G]

theorem action_swap (ρ : G →* Module.End K V) (a c : G) (x : V) :
    ρ a (ρ c x) = ρ c (ρ a x) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm a c, map_mul, Module.End.mul_apply]

theorem mask_commute (ρ : G →* Module.End K V) (t : List (G × Bool)) (a : G) (x : V) :
    mask ρ t (ρ a x) = ρ a (mask ρ t x) := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨c,b⟩
    rw [mask_cons, mask_cons, ih, map_smul, map_add, map_smul, action_swap ρ c a]

/-- Split the nonzero signal along any finite set of involutions while retaining
every zero-mask identity satisfied by the signal, including identities on labels
outside the set. -/
theorem split_signal (ρ : G →* Module.End K V) (hG : ∀ a : G, a * a = 1)
    (x : V) (hx : x ≠ 0) (s : Finset G) :
    ∃ y : V, y ≠ 0 ∧ (∀ t, mask ρ t x = 0 → mask ρ t y = 0) ∧
      ∀ a ∈ s, ∃ c : K, (c = 1 ∨ c = -1) ∧ ρ a y = c • y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, fun _ h => h, by simp⟩
  | insert a s _ ih =>
    obtain ⟨y, hy, hz, hsy⟩ := ih
    by_cases hn : y + ρ a y = 0
    · refine ⟨y, hy, hz, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [neg_one_smul, eq_neg_iff_add_eq_zero, add_comm]
        exact hn
      · exact hsy d hd
    · refine ⟨y + ρ a y, hn, ?_, ?_⟩
      · intro t ht
        rw [map_add, mask_commute, hz t ht, map_zero, add_zero]
      · intro d hd
        rcases Finset.mem_insert.mp hd with he | hd
        · subst d
          refine ⟨1, Or.inl rfl, ?_⟩
          rw [one_smul, map_add, ← Module.End.mul_apply, ← map_mul, hG,
            map_one, Module.End.one_apply, add_comm]
        · obtain ⟨c, hc, hyc⟩ := hsy d hd
          refine ⟨c, hc, ?_⟩
          rw [map_add, action_swap ρ d a, hyc, map_smul, smul_add]

/-- A simultaneous eigenvector determines a homomorphism, with values in {±1}. -/
theorem eigencharacter (ρ : G →* Module.End K V) (y : V) (hy : y ≠ 0)
    (h : ∀ a, ∃ c : K, (c = 1 ∨ c = -1) ∧ ρ a y = c • y) :
    ∃ χ : G →* K, (∀ a, χ a = 1 ∨ χ a = -1) ∧ ∀ a, ρ a y = χ a • y := by
  choose c hc he using h
  have h1 : c 1 = 1 := by
    apply smul_left_injective K hy
    change c 1 • y = (1 : K) • y
    rw [← he, map_one, Module.End.one_apply, one_smul]
  have hm : ∀ a d, c (a * d) = c a * c d := by
    intro a d
    apply smul_left_injective K hy
    change c (a * d) • y = (c a * c d) • y
    rw [← he, map_mul, Module.End.mul_apply, he d, map_smul, he a, smul_smul, mul_comm]
  exact ⟨⟨⟨c, h1⟩, hm⟩, hc, he⟩

theorem mask_eigen (ρ : G →* Module.End K V) (χ : G →* K) (y : V)
    (h : ∀ a, ρ a y = χ a • y) (t : List (G × Bool)) :
    mask ρ t y = value χ t • y := by
  induction t with
  | nil => simp [mask, value]
  | cons h' t ih =>
    rcases h' with ⟨a,b⟩
    rw [mask_cons, ih, map_smul, h, value, mul_smul, mul_smul, add_smul, one_smul,
      mul_smul, smul_comm (χ a) (value χ t)]

/-- Section 5, p. 21. One character simultaneously annihilates *all* masks
declared zero, no matter how many there are or how their labels are correlated. -/
theorem simultaneous [Fintype G] (ρ : G →* Module.End K V)
    (hG : ∀ a : G, a * a = 1) (x : V) (hx : x ≠ 0) :
    ∃ χ : G →* K, (∀ a, χ a = 1 ∨ χ a = -1) ∧
      ∀ t, mask ρ t x = 0 → value χ t = 0 := by
  obtain ⟨y, hy, hz, hsy⟩ := split_signal ρ hG x hx Finset.univ
  obtain ⟨χ, hs, he⟩ := eigencharacter ρ y hy (fun a => hsy a (Finset.mem_univ _))
  refine ⟨χ, hs, ?_⟩
  intro t ht
  have h := hz t ht
  rw [mask_eigen ρ χ y he] at h
  exact (smul_eq_zero.mp h).resolve_right hy

theorem value_of_matches (h2 : (2 : K) ≠ 0) (χ : G →* K) (t : List (G × Bool))
    (h : ∀ p ∈ t, χ p.1 = sign K p.2) : value χ t = 1 := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    have hhead : χ a = sign K b := h _ List.mem_cons_self
    have htail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hs : sign K b * sign K b = 1 := by cases b <;> simp [sign]
    rw [value, hhead, hs, one_add_one_eq_two, htail, mul_one, inv_mul_cancel₀ h2]

/-- The framed profile records only zero masks up to the specified width.
The empty mask is included. -/
def profile (ρ : G →* Module.End K V) (x : V) (b : ℕ) (t : List (G × Bool)) : Prop :=
  t.length ≤ b ∧ mask ρ t x = 0

def Compatible (P : List (G × Bool) → Prop) (χ : G →* K) : Prop :=
  (∀ a, χ a = 1 ∨ χ a = -1) ∧ ∀ t, P t → value χ t = 0

theorem compatible_exists [Fintype G] (ρ : G →* Module.End K V)
    (hG : ∀ a : G, a * a = 1) (x : V) (hx : x ≠ 0) (b : ℕ) :
    ∃ χ : G →* K, Compatible (profile ρ x b) χ := by
  obtain ⟨χ, hs, hz⟩ := simultaneous ρ hG x hx
  exact ⟨χ, hs, fun t ht => hz t ht.2⟩

/-- Choose once per profile. The witness of nonemptiness is proof-irrelevant. -/
noncomputable def select (K : Type*) [Field K] (P : List (G × Bool) → Prop)
    (h : ∃ χ : G →* K, Compatible P χ) : G →* K := Classical.choose h

theorem select_spec (K : Type*) [Field K] (P : List (G × Bool) → Prop)
    (h : ∃ χ : G →* K, Compatible P χ) :
    Compatible P (select K P h) := Classical.choose_spec h

theorem select_eq (K : Type*) [Field K] {P Q : List (G × Bool) → Prop}
    (hP : ∃ χ : G →* K, Compatible P χ) (hQ : ∃ χ : G →* K, Compatible Q χ)
    (h : P = Q) : select K P hP = select K Q hQ := by
  subst Q
  rfl

/-- A declared-zero pattern disagrees with the selected signs at some position. -/
theorem excluded (h2 : (2 : K) ≠ 0) {P : List (G × Bool) → Prop}
    {χ : G →* K} (hc : Compatible P χ) {t : List (G × Bool)} (h : P t) :
    ∃ p ∈ t, χ p.1 ≠ sign K p.2 := by
  classical
  by_contra hn
  have hm : ∀ p ∈ t, χ p.1 = sign K p.2 := by
    intro p hp
    by_contra hbad
    exact hn ⟨p, hp, hbad⟩
  exact zero_ne_one ((hc.2 t h).symm.trans (value_of_matches h2 χ t hm))

/-- A code is invariant if all translates preserve it. -/
def Invariant (ρ : G →* Module.End K V) (C : Submodule K V) : Prop :=
  ∀ a : G, ∀ y ∈ C, ρ a y ∈ C

theorem mask_mem {ρ : G →* Module.End K V} {C : Submodule K V}
    (hC : Invariant ρ C) {y : V} (hy : y ∈ C) (t : List (G × Bool)) :
    mask ρ t y ∈ C := by
  induction t with
  | nil => exact hy
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    rw [mask_cons]
    exact C.smul_mem _ (C.add_mem ih (C.smul_mem _ (hC a _ ih)))

section Words

variable {Ω : Type*}

/-- Pullback of a permutation action, in the left-action convention of §2. -/
def pull (K : Type*) [Field K] {A : Type*} [Group A] (σ : A →* Equiv.Perm Ω) :
    A →* Module.End K (Ω → K) where
  toFun a :=
    { toFun := fun f x => f (σ a⁻¹ x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    ext f x
    change f (σ (1 : A)⁻¹ x) = f x
    rw [inv_one, map_one]
    rfl
  map_mul' := by
    intro a c
    ext f x
    change f (σ (a * c)⁻¹ x) = f (σ c⁻¹ (σ a⁻¹ x))
    rw [mul_inv_rev, map_mul]
    rfl

variable [Fintype Ω]

/-- Unnormalized Hamming distance. Normalizing all counts by the same nonzero
cardinality gives the corresponding statement for relative weights. -/
noncomputable def ham {Y : Type*} (f g : Ω → Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => f x ≠ g x).card

theorem ham_symm {Y : Type*} (f g : Ω → Y) : ham f g = ham g f := by
  classical
  unfold ham
  congr 1
  ext i
  simp [ne_comm]

/-- Union bound on two discrepancy sets. -/
theorem ham_union {U W Y : Type*} {f g : Ω → U} {x y : Ω → W} {u v : Ω → Y}
    (h : ∀ i, x i = y i → u i = v i → f i = g i) :
    ham f g ≤ ham x y + ham u v := by
  classical
  unfold ham
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_cases hxy : x i = y i
  · exact Or.inr (fun huv => hi (h i hxy huv))
  · exact Or.inl hxy

theorem ham_triangle {Y : Type*} (f g u : Ω → Y) :
    ham f u ≤ ham f g + ham g u := ham_union (fun _ h₁ h₂ => h₁.trans h₂)

theorem ham_perm {Y : Type*} (f g : Ω → Y) (s : Equiv.Perm Ω) :
    ham (f ∘ s) (g ∘ s) ≤ ham f g := by
  classical
  unfold ham
  apply Finset.card_le_card_of_injOn s
  · intro i hi
    simpa using hi
  · exact s.injective.injOn

/-- Disagreements in a translated word come from either the word or the action. -/
theorem ham_move {Y : Type*} (f g : Ω → Y) (s t : Equiv.Perm Ω) :
    ham (f ∘ s) (g ∘ t) ≤ ham f g + ham s t := by
  refine le_trans (ham_triangle (f ∘ s) (g ∘ s) (g ∘ t))
    (Nat.add_le_add (ham_perm f g s) ?_)
  classical
  unfold ham
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
  exact fun h => hi (congrArg g h)

/-- Two actions expressed in common coordinates. Each group label may have its
own exceptional set, with no assumption on the union over all labels. -/
theorem ham_mask {σ τ : G →* Equiv.Perm Ω} (f g : Ω → K) (δ : ℕ)
    (hδ : ∀ a, ham (σ a) (τ a) ≤ δ) (t : List (G × Bool)) :
    ham (mask (pull K σ) t f) (mask (pull K τ) t g) + δ ≤
      2 ^ t.length * (ham f g + δ) := by
  induction t with
  | nil => simp [mask]
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    let u := mask (pull K σ) t f
    let v := mask (pull K τ) t g
    have hm : ham (u ∘ σ a⁻¹) (v ∘ τ a⁻¹) ≤ ham u v + δ :=
      le_trans (ham_move u v _ _) (Nat.add_le_add_left (hδ a⁻¹) _)
    have hle : ham (mask (pull K σ) ((a,b)::t) f) (mask (pull K τ) ((a,b)::t) g) ≤
        ham u v + ham (u ∘ σ a⁻¹) (v ∘ τ a⁻¹) := by
      refine ham_union ?_
      intro i hi hj
      rw [mask_cons, mask_cons]
      change (2 : K)⁻¹ * (u i + sign K b * (u ∘ σ a⁻¹) i) =
        (2 : K)⁻¹ * (v i + sign K b * (v ∘ τ a⁻¹) i)
      rw [hi, hj]
    change ham u v + δ ≤ _ at ih
    rw [List.length_cons, pow_succ, mul_comm _ 2, mul_assoc, two_mul]
    omega

/-- Every nonzero codeword has at least `d` nonzero coordinates. -/
def Minimum (C : Submodule K (Ω → K)) (d : ℕ) : Prop :=
  ∀ u ∈ C, u ≠ 0 → d ≤ ham u 0

theorem zero_of_small {σ : G →* Equiv.Perm Ω} {C : Submodule K (Ω → K)}
    {g : Ω → K} {d : ℕ} (hC : Invariant (pull K σ) C)
    (hmin : Minimum C d) (hg : g ∈ C) {t : List (G × Bool)}
    (hs : ham (mask (pull K σ) t g) 0 < d) : mask (pull K σ) t g = 0 := by
  by_contra hn
  exact not_le_of_gt hs (hmin _ (mask_mem hC hg t) hn)

/-- A measured mask on a native word and a repaired codeword may use different
permutations. This is the finite version of the small-weight argument in §5. -/
theorem repaired_zero {σ τ : G →* Equiv.Perm Ω} {f g : Ω → K}
    {C : Submodule K (Ω → K)} {d δ : ℕ} (hC : Invariant (pull K τ) C)
    (hmin : Minimum C d) (hg : g ∈ C) (hδ : ∀ a, ham (σ a) (τ a) ≤ δ)
    {t : List (G × Bool)}
    (hs : ham (mask (pull K σ) t f) 0 + 2 ^ t.length * (ham f g + δ) < d + δ) :
    mask (pull K τ) t g = 0 := by
  apply zero_of_small hC hmin hg
  have hm := ham_mask f g δ hδ t
  have ht := ham_triangle (mask (pull K τ) t g) (mask (pull K σ) t f) 0
  rw [ham_symm (mask (pull K τ) t g) (mask (pull K σ) t f)] at ht
  omega

/-- No union bound over the group or the number of masks. Once two codewords
are in a common coordinate system and the errors are small enough, *all*
profile entries up to width `b` agree simultaneously. -/
theorem profile_transport {σ τ : G →* Equiv.Perm Ω} {f g : Ω → K}
    {C D : Submodule K (Ω → K)} {d δ b : ℕ}
    (hC : Invariant (pull K σ) C) (hD : Invariant (pull K τ) D)
    (hminC : Minimum C d) (hminD : Minimum D d) (hf : f ∈ C) (hg : g ∈ D)
    (hδ : ∀ a, ham (σ a) (τ a) ≤ δ)
    (hs : 2 ^ b * (ham f g + δ) < d + δ) :
    profile (pull K σ) f b = profile (pull K τ) g b := by
  funext t
  apply propext
  have bound : t.length ≤ b → 2 ^ t.length * (ham f g + δ) < d + δ := by
    intro hl
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)) hs
  constructor
  · rintro ⟨hl, hz⟩
    refine ⟨hl, repaired_zero hD hminD hg hδ (f := f) ?_⟩
    simpa [hz, ham] using bound hl
  · rintro ⟨hl, hz⟩
    have hd : ∀ a, ham (τ a) (σ a) ≤ δ := fun a => (ham_symm _ _).le.trans (hδ a)
    refine ⟨hl, repaired_zero hC hminC hf hd (f := g) ?_⟩
    rw [ham_symm g f]
    simpa [hz, ham] using bound hl

/-- One profile-based character excludes every sufficiently accurate forbidden
pattern in the native word. Its choice is independent of the native word,
its permutation implementation, the measured error, and the query. -/
theorem decode [Fintype G] (hG : ∀ a : G, a * a = 1) (h2 : (2 : K) ≠ 0)
    {τ : G →* Equiv.Perm Ω} {g : Ω → K} (hne : g ≠ 0)
    {C : Submodule K (Ω → K)} {d : ℕ} (hC : Invariant (pull K τ) C)
    (hmin : Minimum C d) (hg : g ∈ C) (b : ℕ) :
    let χ := select K (profile (pull K τ) g b)
      (compatible_exists (pull K τ) hG g hne b)
    (∀ a, χ a = 1 ∨ χ a = -1) ∧
    ∀ (σ : G →* Equiv.Perm Ω) (f : Ω → K) (δ : ℕ),
      (∀ a, ham (σ a) (τ a) ≤ δ) →
      ∀ t : List (G × Bool), t.length ≤ b →
        ham (mask (pull K σ) t f) 0 + 2 ^ t.length * (ham f g + δ) < d + δ →
        ∃ p ∈ t, χ p.1 ≠ sign K p.2 := by
  have hc := select_spec K _ (compatible_exists (pull K τ) hG g hne b)
  refine ⟨hc.1, ?_⟩
  intro σ f δ hδ t hl hs
  exact excluded h2 hc ⟨hl, repaired_zero hC hmin hg hδ hs⟩


/-- Each occurrence stores a proposed label, its bit, and the *actual pullback*
permutation applied on that occurrence. Repeated labels may have different actual
permutations. They need neither commute nor form a representation. -/
abbrev Query (A X : Type*) := List (A × Bool × Equiv.Perm X)

def pattern (q : Query G Ω) : List (G × Bool) := q.map fun p => (p.1,p.2.1)

/-- Ordered product in (2.2) on the native approximate shifts. -/
def observed (f : Ω → K) : Query G Ω → Ω → K
  | [] => f
  | (_,b,s) :: q => fun i =>
      (2 : K)⁻¹ * (observed f q i + sign K b * observed f q (s i))

theorem ham_observed {τ : G →* Equiv.Perm Ω} (f g : Ω → K) (δ : ℕ)
    (q : Query G Ω) (hc : ∀ p ∈ q, ham p.2.2 (τ (p.1⁻¹)) ≤ δ) :
    ham (observed f q) (mask (pull K τ) (pattern q) g) + δ ≤
      2 ^ q.length * (ham f g + δ) := by
  induction q with
  | nil => simp [observed, pattern, mask]
  | cons p q ih =>
    rcases p with ⟨a,b,s⟩
    let u := observed f q
    let v := mask (pull K τ) (pattern q) g
    have hm : ham (u ∘ s) (v ∘ τ (a⁻¹)) ≤ ham u v + δ :=
      le_trans (ham_move u v _ _) (Nat.add_le_add_left (hc _ List.mem_cons_self) _)
    have hle : ham (observed f ((a,b,s)::q)) (mask (pull K τ) (pattern ((a,b,s)::q)) g) ≤
        ham u v + ham (u ∘ s) (v ∘ τ (a⁻¹)) := by
      refine ham_union ?_
      intro i hi hj
      change (2 : K)⁻¹ * (u i + sign K b * (u ∘ s) i) =
        (2 : K)⁻¹ * (v i + sign K b * (v ∘ τ (a⁻¹)) i)
      rw [hi, hj]
    specialize ih (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    change ham u v + δ ≤ _ at ih
    rw [List.length_cons, pow_succ, mul_comm _ 2, mul_assoc, two_mul]
    omega

/-- With arbitrary occurrence-wise permutations, every small observed mask
is still excluded by the same character. The comparison is on the common
finite ambient set; construction of that set from partial matches is separate. -/
theorem decode_observed [Fintype G] (hG : ∀ a : G, a * a = 1) (h2 : (2 : K) ≠ 0)
    {τ : G →* Equiv.Perm Ω} {g : Ω → K} (hne : g ≠ 0)
    {C : Submodule K (Ω → K)} {d : ℕ} (hC : Invariant (pull K τ) C)
    (hmin : Minimum C d) (hg : g ∈ C) (b : ℕ) :
    let χ := select K (profile (pull K τ) g b)
      (compatible_exists (pull K τ) hG g hne b)
    (∀ a, χ a = 1 ∨ χ a = -1) ∧
    ∀ (f : Ω → K) (q : Query G Ω) (δ : ℕ), q.length ≤ b →
      (∀ p ∈ q, ham p.2.2 (τ (p.1⁻¹)) ≤ δ) →
      ham (observed f q) 0 + 2 ^ q.length * (ham f g + δ) < d + δ →
      ∃ p ∈ pattern q, χ p.1 ≠ sign K p.2 := by
  have hc := select_spec K _ (compatible_exists (pull K τ) hG g hne b)
  refine ⟨hc.1, ?_⟩
  intro f q δ hl hδ hs
  apply excluded h2 hc
  refine ⟨by simpa [pattern] using hl, zero_of_small hC hmin hg ?_⟩
  have hm := ham_observed f g δ q hδ
  have ht := ham_triangle (mask (pull K τ) (pattern q) g) (observed f q) 0
  rw [ham_symm (mask (pull K τ) (pattern q) g) (observed f q)] at ht
  omega

/-- Decode the sign +1 as bit zero. -/
noncomputable def readBit (χ : G →* K) (a : G) : Bool := by
  classical
  exact if χ a = 1 then false else true

theorem readBit_sign {χ : G →* K} (hs : ∀ a, χ a = 1 ∨ χ a = -1) (a : G) :
    χ a = sign K (readBit χ a) := by
  classical
  by_cases h : χ a = 1
  · simp [readBit, h, sign]
  · simpa [readBit, h, sign] using (hs a).resolve_left h

variable {n : ℕ}

/-- Form a query at the sampled tuple of bits. No independence among the ports
or their pullback permutations is presumed. -/
def query (a : Fin n → G) (s : Fin n → Equiv.Perm Ω) (z : Fin n → Bool) :
    Query G Ω := List.ofFn fun i => (a i, z i, s i)

/-- The accepted branches are dummy tests, contributing exactly zero failures.
A rejected tuple costs the number of points where the field test is nonzero. -/
noncomputable def cost (f : Ω → K) (a : Fin n → G) (s : Fin n → Equiv.Perm Ω)
    (accept : (Fin n → Bool) → Bool) (z : Fin n → Bool) : ℕ :=
  if accept z then 0 else ham (observed f (query a s z)) 0

/-- The uniform bit sampler has exactly this many outcomes, including the
single outcome at arity zero. -/
theorem tuple_count (k : ℕ) : Fintype.card (Fin k → Bool) = 2 ^ k := by
  simp [Fintype.card_fun]

/-- Finite count version of the last mask argument in §5. A rejected tuple
of decoded bits charges at least the distance to the total test cost plus
the indicated repair errors. Dividing the sum by `2^n` gives uniform mean
cost on bit tuples. -/
theorem predicate_bound [Fintype G] (hG : ∀ a : G, a * a = 1) (h2 : (2 : K) ≠ 0)
    {τ : G →* Equiv.Perm Ω} {g : Ω → K} (hne : g ≠ 0)
    {C : Submodule K (Ω → K)} {d : ℕ} (hC : Invariant (pull K τ) C)
    (hmin : Minimum C d) (hg : g ∈ C) (b : ℕ) (hb : n ≤ b)
    (f : Ω → K) (a : Fin n → G) (s : Fin n → Equiv.Perm Ω)
    (accept : (Fin n → Bool) → Bool) (δ : ℕ)
    (hδ : ∀ i, ham (s i) (τ ((a i)⁻¹)) ≤ δ) :
    let χ := select K (profile (pull K τ) g b)
      (compatible_exists (pull K τ) hG g hne b)
    (if accept (readBit χ ∘ a) then 0 else d) ≤
      (∑ z, cost f a s accept z) + 2 ^ n * (ham f g + δ) := by
  classical
  let χ := select K (profile (pull K τ) g b)
    (compatible_exists (pull K τ) hG g hne b)
  let z := readBit χ ∘ a
  let q := query a s z
  have hl : q.length = n := by simp [q, query]
  change (if accept z then 0 else d) ≤ _
  split
  · exact Nat.zero_le _
  next hr =>
    have hc : ham (observed f q) 0 ≤ ∑ w, cost f a s accept w := by
      have hsum : cost f a s accept z ≤ ∑ w, cost f a s accept w :=
        Finset.single_le_sum (f := cost f a s accept) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      simpa [cost, hr, q] using hsum
    have hm : ∀ p ∈ q, ham p.2.2 (τ (p.1⁻¹)) ≤ δ := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hδ i
    obtain ⟨hs, he⟩ := decode_observed hG h2 hne hC hmin hg b
    by_contra h
    have hsmall : ham (observed f q) 0 + 2 ^ q.length * (ham f g + δ) < d + δ := by
      rw [hl]
      omega
    obtain ⟨p, hp, hn⟩ := he f q δ (hl.le.trans hb) hm hsmall
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hn (readBit_sign hs (a i))

/-- Sum over arbitrary joint queries indexed by finite random tapes. The
parameter `δ` may vary with the tape. Dependencies between ports and repeated
queries are unrestricted, and the character is chosen before the tape. -/
theorem joint_bound [Fintype G] {R : Type*} [Fintype R]
    (hG : ∀ a : G, a * a = 1) (h2 : (2 : K) ≠ 0)
    {τ : G →* Equiv.Perm Ω} {g : Ω → K} (hne : g ≠ 0)
    {C : Submodule K (Ω → K)} {d : ℕ} (hC : Invariant (pull K τ) C)
    (hmin : Minimum C d) (hg : g ∈ C) (b : ℕ) (hb : n ≤ b)
    (f : Ω → K) (a : R → Fin n → G) (s : R → Fin n → Equiv.Perm Ω)
    (accept : R → (Fin n → Bool) → Bool) (δ : R → ℕ)
    (hδ : ∀ r i, ham (s r i) (τ ((a r i)⁻¹)) ≤ δ r) :
    let χ := select K (profile (pull K τ) g b)
      (compatible_exists (pull K τ) hG g hne b)
    (∑ r, if accept r (readBit χ ∘ a r) then 0 else d) ≤
      ∑ r, ((∑ z, cost f (a r) (s r) (accept r) z) + 2 ^ n * (ham f g + δ r)) := by
  exact Finset.sum_le_sum (fun r _ =>
    predicate_bound hG h2 hne hC hmin hg b hb f (a r) (s r) (accept r) (δ r) (hδ r))

end Words

end LinearTest.Character
