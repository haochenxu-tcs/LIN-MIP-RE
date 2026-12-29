import LinearTest.Character
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-!
# The affine test and the dual signal

§§2.1–2.2 of *Testing finite arithmetic tables with parity rows*. Translation
acts on functions by pullback along the inverse permutation. We prove the
affine criterion in orbit coordinates, construct the contragredient action
and verify the two field equations on the evaluation signal. The elementary
root calculation permits arbitrary linear entries in a fixed off-diagonal block.
-/

namespace LinearTest.Affine

open LinearTest.Character Multiplicative

variable {G Ω K V A : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A]

/-- The operator `Tₐ - I` in (2.1). -/
def delta (σ : G →* Equiv.Perm Ω) (a : G) (f : Ω → K) : Ω → K :=
  pull K σ a f - f

theorem delta_delta (σ : G →* Equiv.Perm Ω) (a b : G) (f : Ω → K) (x : Ω) :
    delta σ a (delta σ b f) x =
      (f (σ (b⁻¹ * a⁻¹) x) - f (σ (a⁻¹) x)) - (f (σ (b⁻¹) x) - f x) := by
  rw [map_mul]
  rfl

/-- On an orbit with parameter group `A`, vanishing double differences
are equivalent to an affine formula in the parameters. The equivalence
even allows repeated orbit points. -/
theorem test_iff_affine {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
    (σ : Multiplicative A →* Equiv.Perm Ω) (f : Ω → ZMod p) :
    (∀ a b, delta σ a (delta σ b f) = 0) ↔
    ∀ x, ∃ L : A →ₗ[ZMod p] ZMod p, ∀ t, f (σ (ofAdd t) x) = f x + L t := by
  constructor
  · intro h x
    let D : A →+ ZMod p :=
      { toFun := fun t => f (σ (ofAdd t) x) - f x
        map_zero' := by simp
        map_add' := by
          intro a b
          have hh := congrFun (h (ofAdd b)⁻¹ (ofAdd a)⁻¹) x
          rw [delta_delta, inv_inv, inv_inv, Pi.zero_apply, sub_eq_zero] at hh
          rw [ofAdd_add, ← sub_add_sub_cancel _ (f (σ (ofAdd b) x)), hh] }
    refine ⟨D.toZModLinearMap p, ?_⟩
    intro t
    change f (σ (ofAdd t) x) = f x + (f (σ (ofAdd t) x) - f x)
    abel
  · intro h a b
    funext x
    obtain ⟨L, hL⟩ := h x
    have hc (t : Multiplicative A) : f (σ t x) = f x + L t.toAdd := hL t.toAdd
    rw [delta_delta, hc (b⁻¹ * a⁻¹), hc (a⁻¹), hc (b⁻¹), toAdd_mul, map_add,
      Pi.zero_apply]
    abel

/-- Contragredient permutation of the algebraic dual. -/
def dual (ρ : G →* Module.End K V) : G →* Equiv.Perm (V →ₗ[K] K) where
  toFun a :=
    { toFun := fun l => l.comp (ρ (a⁻¹))
      invFun := fun l => l.comp (ρ a)
      left_inv := by
        intro l
        ext v
        change l (ρ (a⁻¹) (ρ a v)) = l v
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := by
        intro l
        ext v
        change l (ρ a (ρ (a⁻¹) v)) = l v
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  map_one' := by
    ext l v
    change l (ρ ((1 : G)⁻¹) v) = l v
    rw [inv_one, map_one, Module.End.one_apply]
  map_mul' := by
    intro a b
    ext l v
    change l (ρ ((a*b)⁻¹) v) = l (ρ (b⁻¹) (ρ (a⁻¹) v))
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]

/-- The signal `l ↦ l(v)` on the dual, linear in `v`. -/
def signal (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] :
    V →ₗ[K] ((V →ₗ[K] K) → K) where
  toFun v l := l v
  map_add' := by
    intro v w
    funext l
    exact map_add l v w
  map_smul' := by
    intro c v
    funext l
    exact map_smul l c v

/-- A nonzero vector gives a nonzero signal, in every characteristic. -/
theorem signal_eq_zero_iff (v : V) : signal K V v = 0 ↔ v = 0 := by
  constructor
  · intro h
    let B := Basis.ofVectorSpace K V
    exact (B.forall_coord_eq_zero_iff).mp (fun i => congrFun h (B.coord i))
  · intro h
    rw [h, map_zero]

theorem signal_translate (ρ : G →* Module.End K V) (a : G) (v : V) :
    pull K (dual ρ) a (signal K V v) = signal K V (ρ a v) := by
  funext l
  change l (ρ ((a⁻¹)⁻¹) v) = l (ρ a v)
  rw [inv_inv]

theorem signal_fixed (ρ : G →* Module.End K V) (a : G) (v : V) (h : ρ a v = v) :
    pull K (dual ρ) a (signal K V v) = signal K V v := by
  rw [signal_translate, h]

theorem signal_delta (ρ : G →* Module.End K V) (a : G) (v : V) :
    delta (dual ρ) a (signal K V v) = signal K V ((ρ a - 1) v) := by
  rw [delta, signal_translate, LinearMap.sub_apply, Module.End.one_apply, map_sub]

/-- Exact correspondence for (2.1), including the converse. -/
theorem affine_signal_iff (ρ : G →* Module.End K V) (a b : G) (v : V) :
    delta (dual ρ) a (delta (dual ρ) b (signal K V v)) = 0 ↔
      ((ρ a - 1) * (ρ b - 1)) v = 0 := by
  rw [signal_delta, signal_delta, signal_eq_zero_iff, Module.End.mul_apply]

/-- The ordered field mask on the dual signal is evaluation of the ordered
mask applied to the original vector, even if the entire group is nonabelian. -/
theorem signal_mask (ρ : G →* Module.End K V) (v : V) (t : List (G × Bool)) :
    mask (pull K (dual ρ)) t (signal K V v) = signal K V (mask ρ t v) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    rw [mask_cons, mask_cons, ih, signal_translate, map_smul, map_add, map_smul]

/-- Exact correspondence for (2.2). -/
theorem forbidden_signal_iff (ρ : G →* Module.End K V) (v : V) (t : List (G × Bool)) :
    mask (pull K (dual ρ)) t (signal K V v) = 0 ↔ mask ρ t v = 0 := by
  rw [signal_mask, signal_eq_zero_iff]

section Roots

variable {ι : Type*} [DecidableEq ι]

/-- One off-diagonal block, reading column j and writing row i. -/
def block (i j : ι) (T : Module.End K V) : Module.End K (ι → V) where
  toFun x r := if r = i then T (x j) else 0
  map_add' := by
    intro x y
    funext r
    by_cases h : r = i <;> simp [h]
  map_smul' := by
    intro c x
    funext r
    by_cases h : r = i <;> simp [h]

theorem block_zero (i j : ι) : block i j (0 : Module.End K V) = 0 := by
  ext x r
  simp [block]

theorem block_add (i j : ι) (T U : Module.End K V) :
    block i j (T + U) = block i j T + block i j U := by
  ext x r
  by_cases h : r = i <;> simp [h, block]

/-- Products vanish for *two different* parameters in the same root. -/
theorem block_mul (i j : ι) (hij : i ≠ j) (T U : Module.End K V) :
    block i j T * block i j U = 0 := by
  ext x r
  simp [block, hij.symm]

/-- The unipotent root representation with additive parameter map T.
For the six-copy module take three indices and use a two-copy space for V. -/
def root (i j : ι) (hij : i ≠ j) (T : A →+ Module.End K V) :
    Multiplicative A →* Module.End K (ι → V) where
  toFun a := 1 + block i j (T a.toAdd)
  map_one' := by rw [toAdd_one, map_zero, block_zero, add_zero]
  map_mul' := by
    intro a b
    rw [toAdd_mul, map_add, block_add, add_mul, one_mul, mul_add, block_mul i j hij,
      mul_one, add_zero]
    abel

theorem root_test (i j : ι) (hij : i ≠ j) (T : A →+ Module.End K V)
    (a b : Multiplicative A) (v : ι → V) :
    delta (dual (root i j hij T)) a (delta (dual (root i j hij T)) b (signal K _ v)) = 0 := by
  apply (affine_signal_iff _ _ _ _).mpr
  change ((1 + block i j (T a.toAdd) - 1) * (1 + block i j (T b.toAdd) - 1)) v = 0
  rw [add_sub_cancel_left, add_sub_cancel_left, block_mul i j hij]
  rfl

theorem root_affine {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    (i j : ι) (hij : i ≠ j) (T : A →+ Module.End (ZMod p) B) (v : ι → B)
    (l : (ι → B) →ₗ[ZMod p] ZMod p) :
    ∃ L : A →ₗ[ZMod p] ZMod p, ∀ t : A,
      dual (root i j hij T) (ofAdd t) l v = l v + L t :=
  (test_iff_affine (dual (root i j hij T)) (signal (ZMod p) _ v)).mp
    (fun a b => root_test i j hij T a b v) l

end Roots

section BasisSigns

variable {I : Type*}

/-- A signed diagonal action on the bit ports of the current query. Other
elements of the representation are unrestricted. -/
def DiagonalOn (ρ : G →* Module.End K (I → K)) (bit : G → I → Bool)
    (t : List (G × Bool)) : Prop :=
  ∀ p ∈ t, ∀ (x : I → K) (i : I), ρ p.1 x i = sign K (bit p.1 i) * x i

/-- Two opposite signs in the diagonal projection cancel. -/
theorem cancel_sign (K : Type*) [Field K] (a b : Bool) (h : a ≠ b) (c : K) :
    c + sign K a * (sign K b * c) = 0 := by
  cases a <;> cases b <;> simp_all [sign]

theorem mask_zero_coord (ρ : G →* Module.End K (I → K)) (bit : G → I → Bool)
    (t : List (G × Bool)) (hd : DiagonalOn ρ bit t) (i : I)
    (h : ∃ p ∈ t, p.2 ≠ bit p.1 i) (v : I → K) : mask ρ t v i = 0 := by
  induction t with
  | nil => simp at h
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    rw [mask_cons, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      show ρ a (mask ρ t v) i = sign K (bit a i) * mask ρ t v i from
        hd _ List.mem_cons_self _ i]
    obtain ⟨q, hq, hbad⟩ := h
    rcases List.mem_cons.mp hq with he | he
    · subst q
      rw [cancel_sign K b (bit a i) hbad, mul_zero]
    · have ht : DiagonalOn ρ bit t := fun p hp => hd p (List.mem_cons_of_mem _ hp)
      rw [ih ht ⟨q, he, hbad⟩]
      simp

/-- If the proposed signs fail at every basis coordinate, the entire
mask is zero. This includes inconsistent duplicate ports. -/
theorem forbidden_diagonal (ρ : G →* Module.End K (I → K)) (bit : G → I → Bool)
    (t : List (G × Bool)) (hd : DiagonalOn ρ bit t)
    (h : ∀ i, ∃ p ∈ t, p.2 ≠ bit p.1 i) : mask ρ t = 0 := by
  ext x i
  exact mask_zero_coord ρ bit t hd i (h i) x

theorem forbidden_dual (ρ : G →* Module.End K (I → K)) (bit : G → I → Bool)
    (t : List (G × Bool)) (hd : DiagonalOn ρ bit t)
    (h : ∀ i, ∃ p ∈ t, p.2 ≠ bit p.1 i) (v : I → K) :
    mask (pull K (dual ρ)) t (signal K _ v) = 0 := by
  rw [forbidden_signal_iff, forbidden_diagonal ρ bit t hd h]
  rfl

/-- The sum of the basis vectors on a distinguished copy. -/
def marked (K : Type*) [Field K] (I : Type*) {J : Type*} [DecidableEq J]
    (c : J) : (J × I) → K := fun i => if i.1 = c then 1 else 0

theorem marked_signal_ne_zero (K : Type*) [Field K] (I : Type*) [Nonempty I]
    {J : Type*} [DecidableEq J] (c : J) :
    signal K _ (marked K I c) ≠ 0 := by
  intro hz
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := congrFun ((signal_eq_zero_iff _).mp hz) (c, i)
  simp [marked] at h

/-- The chart permutations act within each copy, so fix the marked signal. -/
theorem marked_signal_fixed {J : Type*} [DecidableEq J] (c : J)
    (ρ : G →* Module.End K ((J × I) → K)) (a : G) (s : Equiv.Perm (J × I))
    (hp : ∀ x i, ρ a x i = x (s i)) (hc : ∀ i, (s i).1 = i.1) :
    pull K (dual ρ) a (signal K _ (marked K I c)) = signal K _ (marked K I c) := by
  apply signal_fixed
  funext i
  rw [hp]
  simp [marked, hc]

end BasisSigns

end LinearTest.Affine
