import Recovery.HonRepresentation
import Recovery.HonConjugation

/-! # Fixed bit words and chart conjugations in a concrete system

Both signs of each integral chart generator are included. Every
cyclic-root label is tested against every bit mark. Any additional
finite true relators can be included in the very same sampler.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Generate
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Panel Lift Matrix
open scoped Classical Matrix

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]

abbrev H (r p : ℕ) (J : Type) := Coeff p (Space r p J)
abbrev Symbols (r p : ℕ) (J : Type) := Outer r J (H r p J)
abbrev RootLabel (r p : ℕ) (J : Type) := Three × H r p J
abbrev EntryName (r p : ℕ) (J : Type) :=
  J ⊕ (J × RootLabel r p J) ⊕ (Controls r × Bool × RootLabel r p J)

theorem central_ring (j : J) (x : MonoidAlgebra (ZMod p) (T r J)) :
    Commute (MonoidAlgebra.of (ZMod p) _ (mark r j)) x := by
  induction x using MonoidAlgebra.induction_on with
  | hM t => exact (mark_central r j t).map _
  | hadd x y hx hy => exact hx.add_right hy
  | hsmul k x hx =>
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m : ZMod p) = k := ⟨k.val,ZMod.natCast_zmod_val k⟩
    change _ * _ = _ * _
    rw [Nat.cast_smul_eq_nsmul,mul_smul_comm,smul_mul_assoc,hx.eq]

theorem central_matrix {R : Type} [Ring R] (I : Type) [Fintype I] [DecidableEq I]
    (a : R) (h : ∀ x, Commute a x) (A : Matrix I I R) : Commute (Matrix.scalar I a) A := by
  change _ * _ = _ * _
  ext i j
  simp [Matrix.scalar,Matrix.diagonal_mul,Matrix.mul_diagonal,(h (A i j)).eq]

def bitLabel (r p : ℕ) (j : J) : Symbols r p J := .inr (.inl j)

theorem central (j : J) (a : Three) (h : H r p J) :
    Commute (group (directionMap r p J) (bitLabel r p j))
      (group (directionMap r p J) (outerRoot a h)) := by
  let x := MonoidAlgebra.of (ZMod p) (T r J) (mark r j)
  have hx : x*x = 1 := by unfold x; rw [← map_mul,mark_square,map_one]
  obtain ⟨u,hu,he⟩ := Torus.scalar_mem x hx
  have hb : group (directionMap r p J) (bitLabel r p j) = extend r p J u := by
    apply Units.ext
    change Matrix.scalar Three (Matrix.scalar Two
      (MonoidAlgebra.of (ZMod p) _ (includeTags r J (mark r j)))) =
      (embed r p J).mapMatrix.mapMatrix u.val
    rw [he,← embed_of]
    ext i l a b
    by_cases hi : i = l <;> by_cases ha : a = b <;>
      simp [RingHom.mapMatrix_apply,Matrix.scalar,Matrix.diagonal,hi,ha,x]
  rw [hb,outerRoot_eq]
  apply Commute.map
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,he]
  exact (central_matrix Three _ (central_matrix Two x (central_ring j)) _).eq

def chartLabel : Controls r → Symbols r p J
  | .inl m => .inl m
  | .inr a => .inr (.inr (.inr a))

theorem chartLabel_eval (x : Controls r) :
    group (directionMap r p J) (chartLabel x) = chart p J (motion x) := by
  cases x <;> rfl

def check : EntryName r p J → W (Symbols r p J)
  | .inl j =>
    rel (single (bitLabel r p j)) (rename rootOf (bit_expression r p j).choose)
  | .inr (.inl (j,a,h)) => commuteWord (single (bitLabel r p j)) (outerRoot a h)
  | .inr (.inr (x,s,a,h)) =>
    rel [(chartLabel x,!s),(outerRoot a h,true),(chartLabel x,s)]
      (rename rootOf (chart_expression (if s then (motion x)⁻¹ else motion x) a h).choose)

theorem check_eq (x : EntryName r p J) :
    word (Atom.orient (group (directionMap r p J))) (check x) = 1 := by
  rcases x with j|⟨j,a,h⟩|⟨g,s,a,h⟩
  · rw [check,rel,MarkerWord.append,inv_eval,eval_single,(bit_expression r p j).choose_spec]
    exact mul_inv_cancel _
  · rw [check]
    apply eval_commute
    rw [eval_single]
    exact central j a h
  · rw [check,rel,MarkerWord.append,inv_eval,mul_inv_eq_one,
      (chart_expression (if s then (motion g)⁻¹ else motion g) a h).choose_spec]
    cases s <;> simp [word,Atom.orient,chartLabel_eval,chart,mul_assoc]

/-- The generating family of the coefficient space need not be a
basis. Every pair of names whose actual matrix entries agree is
identified, including all linear dependencies in the first root. -/
abbrev Alias (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] :=
  {z : Three × H r p J × H r p J // baseCoeff z.1 z.2.1 = baseCoeff z.1 z.2.2}

def aliasWord (z : Alias r p J) :=
  rel (single (outerRoot z.val.1 z.val.2.1)) (single (outerRoot z.val.1 z.val.2.2))

theorem alias_eq (z : Alias r p J) :
    word (Atom.orient (group (directionMap r p J))) (aliasWord z) = 1 := by
  rw [aliasWord,rel,MarkerWord.append,inv_eval,eval_single,eval_single,
    outerRoot_eq,outerRoot_eq,z.property,mul_inv_cancel]

def required (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] :
    Laws (directionMap r p J) :=
  (Finset.univ.image (fun x : EntryName r p J => ⟨check x,check_eq x⟩)) ∪
  (Finset.univ.image (fun z : Alias r p J => ⟨aliasWord z,alias_eq z⟩))

theorem includes (x : EntryName r p J) : (⟨check x,check_eq x⟩ : {w : W (Symbols r p J) //
    word (Atom.orient (group (directionMap r p J))) w = 1}) ∈ required r p J :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

theorem includes_alias (z : Alias r p J) : (⟨aliasWord z,alias_eq z⟩ : {w : W (Symbols r p J) //
    word (Atom.orient (group (directionMap r p J))) w = 1}) ∈ required r p J :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)

def concrete (k p : ℕ) [Fact p.Prime] (σ : J → Shape r)
    (R : Relators r J (H r p J)) (C : Laws (directionMap r p J)) : System r k J (H r p J) :=
  full (directionMap r p J) k σ R (required r p J ∪ C)

end LinearTest.Hon.Generate
