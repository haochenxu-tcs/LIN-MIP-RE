import LinearTest.BlockAction
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Finite unitary matrices for the two parity doublings of P 3.1

The same homomorphism is applied to each shared or private letter. The
direct sum over the finite image is doubled twice. Its squared norm agrees
with the weight preserved by the block construction. Orthonormal coordinates
give genuine unitary matrices, including the required negative identity.
-/

noncomputable section
namespace LinearTest.Parity
open Gadgets Words Matrix
open scoped InnerProductSpace

section Transport

variable {I G H : Type*} [Group G] [Group H] (f : G →* H)

private theorem inv_map {a : G} (h : a*a = 1) : f a * f a = 1 := by
  rw [← map_mul, h, map_one]

def mapSeven (s : Seven G) : Seven H :=
  ⟨f s.r₁, f s.r₂, f s.r₃, f s.r₄, f s.r₅, f s.r₆, f s.r₇⟩

theorem mapSeven_inv {s : Seven G} (hs : s.Involutive) : (mapSeven f s).Involutive :=
  ⟨inv_map f hs.h₁, inv_map f hs.h₂, inv_map f hs.h₃, inv_map f hs.h₄,
   inv_map f hs.h₅, inv_map f hs.h₆, inv_map f hs.h₇⟩

def mapLetter (a : Letter G) : Letter H :=
  ⟨f a.x, ⟨f a.p.y, f a.p.z, f a.p.w, mapSeven f a.p.swapWitness⟩,
    inv_map f a.hx, inv_map f a.hy, inv_map f a.hz, inv_map f a.hw, mapSeven_inv f a.hswap⟩

def mapAux (a : Aux G) : Aux H :=
  ⟨f a.slack, inv_map f a.hslack, mapSeven f a.r, mapSeven_inv f a.hr⟩

def mapGlobal (A : Global I G) : Global I H :=
  ⟨mapLetter f ∘ A.Y, mapLetter f ∘ A.Z, mapLetter f ∘ A.X, mapLetter f ∘ A.K,
   mapLetter f A.P, mapLetter f A.Q, f A.f, inv_map f A.hf, mapAux f ∘ A.qAux, mapAux f ∘ A.pAux⟩

def mapPath (C : Path G) : Path H := ⟨mapLetter f ∘ C.v, mapAux f ∘ C.t⟩

def mapLocal (B : Local G) : Local H :=
  ⟨mapPath f B.p, mapPath f B.q, fun i j => f (B.s i j), fun i j => inv_map f (B.hs i j)⟩

def mapTriple (r : Triple G) : Triple H := (f r.1, f r.2.1, f r.2.2)

private theorem mapExpand (a : G) (b c d : Letter G) (t : Aux G) :
    expand (f a) (mapLetter f b) (mapLetter f c) (mapLetter f d) (mapAux f t) =
      (expand a b c d t).map (mapTriple f) := rfl

variable (A : Global I G) (B : Local G)

private theorem mapCross (z : G) (k : ℕ) (w : List I) :
    crossings (mapGlobal f A) (mapLocal f B) (f z) k w =
      (crossings A B z k w).map (mapTriple f) := by
  induction w with
  | nil => rfl
  | cons i t ih => rw [crossings, crossings, List.map_cons, ih]; rfl

private theorem mapPorts (w : List I) :
    ports (mapGlobal f A) (mapLocal f B) w = (ports A B w).map (mapTriple f) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [ports, List.map_append, ih, ← mapCross f, ← mapExpand f]
    rfl

private theorem mapSteps (C : Path G) (w : List I) :
    steps (mapGlobal f A) (mapPath f C) w = (steps A C w).map (mapTriple f) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    simp only [steps, List.map_append, ih, ← mapExpand f]
    rfl

theorem mapRows (w : List I) :
    rows (mapGlobal f A) (mapLocal f B) w = (rows A B w).map (mapTriple f) := by
  simp only [rows, List.map_append, mapPorts, ← mapSteps]
  rfl

end Transport

section Coordinates

variable {E V G n : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup V] [Module ℂ V] [Group G] [Fintype n] [DecidableEq n]

private def forgetUnitary : unitary (E →ₗ[ℂ] E) →* (E ≃ₗ[ℂ] E) where
  toFun a := LinearEquiv.ofLinear a.val (star a.val) a.property.2 a.property.1
  map_one' := LinearEquiv.ext (fun _ => rfl)
  map_mul' _ _ := LinearEquiv.ext (fun _ => rfl)

private theorem unitary_norm_sq (a : unitary (E →ₗ[ℂ] E)) (x : E) :
    ‖forgetUnitary a x‖^2 = ‖x‖^2 := by
  change ‖a.val x‖^2 = _
  have ha : star a.val * a.val = 1 := a.property.1
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ← LinearMap.adjoint_inner_right, ← LinearMap.star_eq_adjoint,
    ← Module.End.mul_apply, ha, Module.End.one_apply]

private def fromMatrix (b : OrthonormalBasis n ℂ E) :
    unitaryGroup n ℂ →* (E ≃ₗ[ℂ] E) :=
  forgetUnitary.comp (unitary.map (LinearMap.toMatrixOrthonormal b).symm)

private theorem fromMatrix_sq (b : OrthonormalBasis n ℂ E) (a : unitaryGroup n ℂ) (x : E) :
    ‖fromMatrix b a x‖^2 = ‖x‖^2 :=
  unitary_norm_sq (unitary.map (LinearMap.toMatrixOrthonormal b).symm a) x

private theorem fromMatrix_neg (b : OrthonormalBasis n ℂ E) (x : E) :
    fromMatrix b (-1) x = -x := by
  change (LinearMap.toMatrixOrthonormal b).symm (-1) x = _
  rw [map_neg, map_one]
  rfl

variable (b : OrthonormalBasis n ℂ E) (e : E ≃ₗ[ℂ] V) (ρ : G →* (V ≃ₗ[ℂ] V))
  (hp : ∀ g x, ‖e.symm (ρ g x)‖ = ‖e.symm x‖)

private def rotate (g : G) : E ≃ₗ[ℂ] E := (e.trans (ρ g)).trans e.symm

include hp in
private theorem rotate_unitary (g : G) :
    LinearMap.toMatrixOrthonormal b (rotate e ρ g).toLinearMap ∈ unitaryGroup n ℂ := by
  let U : E ≃ₗᵢ[ℂ] E :=
    ⟨rotate e ρ g, fun x => (hp g (e x)).trans (by rw [e.symm_apply_apply])⟩
  have h : star (rotate e ρ g).toLinearMap * (rotate e ρ g).toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [Module.End.mul_apply, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
    exact U.inner_map_map y x
  rw [mem_unitaryGroup_iff', ← map_star, ← map_mul, h, map_one]

private def coordinateRep (hp : ∀ g x, ‖e.symm (ρ g x)‖ = ‖e.symm x‖) :
    G →* unitaryGroup n ℂ where
  toFun g := ⟨_, rotate_unitary b e ρ hp g⟩
  map_one' := by
    apply Subtype.ext
    have h : (rotate e ρ 1).toLinearMap = 1 := by
      apply LinearMap.ext
      intro x
      change e.symm (ρ 1 (e x)) = x
      rw [map_one]
      exact e.symm_apply_apply _
    exact (congrArg (LinearMap.toMatrixOrthonormal b) h).trans (map_one _)
  map_mul' g k := by
    apply Subtype.ext
    have h : (rotate e ρ (g*k)).toLinearMap =
        (rotate e ρ g).toLinearMap * (rotate e ρ k).toLinearMap := by
      apply LinearMap.ext
      intro x
      change e.symm (ρ (g*k) (e x)) = e.symm (ρ g (e (e.symm (ρ k (e x)))))
      rw [map_mul, LinearEquiv.mul_apply, e.apply_symm_apply]
    exact (congrArg (LinearMap.toMatrixOrthonormal b) h).trans (map_mul _ _ _)

private theorem coordinateRep_identity (g : G) (hg : ρ g = 1) :
    coordinateRep b e ρ hp g = 1 := by
  apply Subtype.ext
  have h : (rotate e ρ g).toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    change e.symm (ρ g (e x)) = x
    rw [hg]
    exact e.symm_apply_apply _
  exact (congrArg (LinearMap.toMatrixOrthonormal b) h).trans (map_one _)

private theorem coordinateRep_pin (g : G) (hg : ∀ x, ρ g x = -x) :
    (coordinateRep b e ρ hp g).val = -1 := by
  have h : (rotate e ρ g).toLinearMap = -1 := by
    apply LinearMap.ext
    intro x
    change e.symm (ρ g (e x)) = -x
    rw [hg, map_neg, e.symm_apply_apply]
  change LinearMap.toMatrixOrthonormal b _ = _
  rw [h, map_neg, map_one]

end Coordinates

section Doubling

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup V] [Module ℂ V]

private abbrev Two (E : Type) := PiLp 2 (fun _ : Fin 2 => E)

private def twoEquiv (e : E ≃ₗ[ℂ] V) : Two E ≃ₗ[ℂ] V × V :=
  (WithLp.linearEquiv 2 ℂ (Fin 2 → E)).trans
    ((LinearEquiv.piFinTwo ℂ (fun _ => E)).trans (e.prodCongr e))

private theorem twoWeight (e : E ≃ₗ[ℂ] V) (q : V → ℝ)
    (h : ∀ x, q (e x) = ‖x‖^2) (x : Two E) :
    weight q (twoEquiv e x) = ‖x‖^2 := by
  change q (e (x 0)) + q (e (x 1)) = ‖x‖^2
  rw [h, h, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

variable {F : Type} [Fintype F]

private theorem fourWeight (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (F : Type) [Fintype F] :
    ∃ e : Two (Two (PiLp 2 (fun _ : F => V))) ≃ₗ[ℂ] Four (F → V),
      ∀ x, weight (weight (energy (fun v : V => ‖v‖^2))) (e x) = ‖x‖^2 := by
  let e := WithLp.linearEquiv 2 ℂ (F → V)
  have h (x : PiLp 2 (fun _ : F => V)) :
      energy (fun v : V => ‖v‖^2) (e x) = ‖x‖^2 :=
    (PiLp.norm_sq_eq_of_L2 _ x).symm
  exact ⟨twoEquiv (twoEquiv e), twoWeight _ _ (twoWeight e _ h)⟩

end Doubling

section Model

variable {I F V : Type} [Group F] [Fintype F] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- The common choice of basis is made on the doubled direct sum. No
change of basis depends on the word. -/
theorem isometric_coordinates (π : F →* (V ≃ₗ[ℂ] V))
    (hπ : ∀ a x, ‖π a x‖^2 = ‖x‖^2) (g : I → F) (hg : ∀ i, g i * g i = 1) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
      ∃ A : Global I (unitaryGroup n ℂ),
        (∀ w : List I, word g w = 1 → ∃ B : Local (unitaryGroup n ℂ),
          B.p.v 0 = A.P ∧ B.p.v w.length = A.P ∧
          B.q.v 0 = A.Q ∧ B.q.v w.length = A.Q ∧ Satisfied (rows A B w)) ∧
        ∀ i, (∀ x, π (g i) x = -x) → (A.Y i).x.val = -1 := by
  let q := fun v : V => ‖v‖^2
  obtain ⟨A, _, hpin, hrows⟩ := isometric π q hπ g hg
  let E := Two (Two (PiLp 2 (fun _ : F => V)))
  obtain ⟨e,he⟩ := fourWeight V F
  let ρ := interpret ℂ F q
  have he' (v : Four (F → V)) : weight (weight (energy q)) v = ‖e.symm v‖^2 := by
    simpa only [e.apply_symm_apply] using he (e.symm v)
  have hp (a : Twice (OnSum ℂ F q)) (v : Four (F → V)) :
      ‖e.symm (ρ a v)‖ = ‖e.symm v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← he', ← he']
    exact interpret_preserves q a v
  let b := stdOrthonormalBasis ℂ E
  let f := coordinateRep b e ρ hp
  refine ⟨Fin (Module.finrank ℂ E), inferInstance, inferInstance, ?_,
    mapGlobal f A, ?_, ?_⟩
  · rw [Fintype.card_fin]
    exact Module.finrank_pos
  · intro w hw
    obtain ⟨B,bp,bp',bq,bq',hb⟩ := hrows w hw
    refine ⟨mapLocal f B, congrArg (mapLetter f) bp, congrArg (mapLetter f) bp',
      congrArg (mapLetter f) bq, congrArg (mapLetter f) bq', ?_⟩
    rw [mapRows]
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨a,bc⟩ := s
    obtain ⟨c,d⟩ := bc
    have ht := hb (a,c,d) hs
    change Row (f a) (f c) (f d)
    have hrow : Row (ρ a) (ρ c) (ρ d) := ht
    have h1 (a : Twice (OnSum ℂ F q)) (ha : ρ a = 1) : f a = 1 :=
      coordinateRep_identity b e ρ hp a ha
    constructor
    · rw [← map_mul]; exact h1 _ (by rw [map_mul, hrow.x2])
    · rw [← map_mul]; exact h1 _ (by rw [map_mul, hrow.y2])
    · rw [← map_mul]; exact h1 _ (by rw [map_mul, hrow.z2])
    · rw [← map_mul, ← map_mul]; exact h1 _ (by rw [map_mul, map_mul, hrow.prod])
  · intro i hi
    exact coordinateRep_pin b e ρ hp _ (hpin i hi)

/-- Finite positive dimension and simultaneous exact realization of all
expanded triples, preserving every original letter pinned to minus identity. -/
theorem isometric_matrix {d : ℕ} (π : F →* unitaryGroup (Fin d) ℂ) (hd : 0 < d)
    (g : I → F) (hg : ∀ i, g i * g i = 1) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), 0 < Fintype.card n ∧
      ∃ A : Global I (unitaryGroup n ℂ),
        (∀ w : List I, word g w = 1 → ∃ B : Local (unitaryGroup n ℂ),
          B.p.v 0 = A.P ∧ B.p.v w.length = A.P ∧
          B.q.v 0 = A.Q ∧ B.q.v w.length = A.Q ∧ Satisfied (rows A B w)) ∧
        ∀ i, π (g i) = -1 → (A.Y i).x.val = -1 := by
  letI : NeZero d := ⟨hd.ne'⟩
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  obtain ⟨n, hn, hde, hp, A, hrows, hpin⟩ :=
    isometric_coordinates ((fromMatrix b).comp π) (fun a => fromMatrix_sq b (π a)) g hg
  refine ⟨n, hn, hde, hp, A, hrows, fun i hi => hpin i ?_⟩
  intro x
  rw [MonoidHom.comp_apply, hi]
  exact fromMatrix_neg b x

end Model

end LinearTest.Parity
