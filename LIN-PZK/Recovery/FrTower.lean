import Recovery.FrCoverage
import LinearTest.Sofic
import LinearTest.DrawLimits

/-! Diagonal powers on the *whole* ambient point set. Only colors
are read on the first coordinate. In particular no separation estimate
for a group acting on a product is pulled back along a projection. -/
noncomputable section
namespace LinearTest.Framing.Tower
open Draw Draw.Plan Test Words BitGame BitGame.ExternalPorts Equiv Atom Finset
open scoped Classical BigOperators
variable {X I : Type} {n : ℕ}

abbrev copies (X : Type) (n : ℕ) := Pt (fun _ : Fin n → X => 1)
def forget (X : Type) (n : ℕ) : copies X n ≃ (Fin n → X) where
  toFun x := x.1
  invFun x := ⟨x,0⟩
  left_inv := by rintro ⟨x,t⟩; have h : (0 : Fin 1) = t := Subsingleton.elim _ _; simp [h]
  right_inv _ := rfl

def diag (X : Type) (n : ℕ) : Perm X →* Perm (copies X n) where
  toFun U := ((forget X n).trans (Sofic.diagonal X n U)).trans (forget X n).symm
  map_one' := by apply Equiv.ext; intro x; simp
  map_mul' := by intro u v; apply Equiv.ext; intro x; simp [Perm.mul_apply]

theorem diag_apply (U : Perm X) (x : copies X n) (j : Fin n) :
    (diag X n U x).1 j = U (x.1 j) := rfl

theorem density_eq {Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (s : Set Y) :
    ExpanderMass.density (e ⁻¹' s) = ExpanderMass.density s := by
  unfold ExpanderMass.density ExpanderMass.points
  rw [Fintype.card_congr e]
  congr 2
  exact card_bijective e e.bijective (fun x => by simp)

theorem distance [Fintype X] [Nonempty X] (U V : Perm X) (n : ℕ) :
    Hamming.d (diag X n U) (diag X n V) ≤ (n:ℝ) * Hamming.d U V := by
  refine le_trans (le_of_eq ?_) (Sofic.d_pow_le U V n)
  unfold Hamming.d
  rw [← density_eq (forget X n) {x | Sofic.diagonal X n U x ≠ Sofic.diagonal X n V x}]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_setOf_eq,Ne,diag,MonoidHom.coe_mk,OneHom.coe_mk,
    Equiv.trans_apply,(forget X n).symm.injective.eq_iff]

variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem failure_eq [Fintype X] [Nonempty X] (f : X → ZMod p) (j : Fin n) :
    failure (fun x : copies X n => f (x.1 j)) = failure f := by
  rw [← Sofic.field_mean j f]
  unfold Atom.failure
  rw [Fintype.card_congr (forget X n)]
  congr 2
  exact card_bijective (forget X n) (forget X n).bijective (fun x => by simp [forget])

theorem mask (S : I → Perm X) (l : List (Test.Port I)) (f : X → ZMod p)
    (j : Fin n) (x : copies X n) :
    Character.observed (fun z : copies X n => f (z.1 j)) (queries (fun i => diag X n (S i)) l) x =
      Character.observed f (queries S l) (x.1 j) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    have ha : ((word (orient (fun i => diag X n (S i))) a.1)⁻¹ x).1 j =
        (word (orient S) a.1)⁻¹ (x.1 j) := by
      rw [← Test.word_map (diag X n) S,← map_inv,diag_apply]
    unfold queries at ih ⊢
    simp only [List.map_cons,Character.observed,ih,ha]

theorem second (S : I → Perm X) (a b : W I) (f : X → ZMod p) (j : Fin n)
    (x : copies X n) :
    Affine.delta (MonoidHom.id _) (word (orient (fun i => diag X n (S i))) a)
      (Affine.delta (MonoidHom.id _) (word (orient (fun i => diag X n (S i))) b)
        (fun z : copies X n => f (z.1 j))) x =
    Affine.delta (MonoidHom.id _) (word (orient S) a)
      (Affine.delta (MonoidHom.id _) (word (orient S) b) f) (x.1 j) := by
  simp only [Affine.delta_delta,MonoidHom.id_apply,← Test.word_map,← map_inv,← map_mul,diag_apply]

variable {r k : ℕ} {O : Type} {P : Plan r k O} (S : P.Points p) (j : Fin n)
def power : P.Points p where
  A := Fin n → Pt S.dim
  dim _ := 1
  f x := liftColor S.dim S.f (x j)
  native a := diag _ n (S.native a)
  external a := diag _ n (S.external a)

omit [Fact p.Prime] in
theorem read : (power S j).read = fun a => diag _ n (S.read a) := by
  funext a
  cases a <;> rfl

theorem point_bound [Nonempty (Pt S.dim)] (u : W P.Alphabet → Bool) (t : Test P.Alphabet) :
    pointLoss u (power S j).read (power S j).f t ≤ (n:ℝ) * pointLoss u S.read S.f t := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (Fin.pos j))
  rw [read]
  cases t with
  | raw w =>
    rw [pointLoss,pointLoss]
    split
    · rw [← Test.word_map (diag _ n) S.read,Plan.Roster.ham_d,Plan.Roster.ham_d]
      simpa only [map_one] using distance (word (orient S.read) w) 1 n
    · simp
  | mask l =>
    refine le_trans ?_ (le_mul_of_one_le_left (pointLoss_nn ..) h)
    rw [pointLoss,pointLoss]
    exact le_of_eq ((congrArg Atom.failure (funext (mask S.read l (liftColor S.dim S.f) j))).trans
      (failure_eq _ j))
  | second a b =>
    refine le_trans ?_ (le_mul_of_one_le_left (pointLoss_nn ..) h)
    rw [pointLoss,pointLoss]
    exact le_of_eq ((congrArg Atom.failure (funext (second S.read a b (liftColor S.dim S.f) j))).trans
      (failure_eq _ j))

theorem power_bound [Nonempty (Pt S.dim)] (v : P.Base) (u : W P.Alphabet → Bool) :
    (power S j).error v u ≤ (n:ℝ) * S.error v u := by
  rw [Points.error,Points.error,Finset.mul_expect]
  exact expect_le_expect fun _ _ => point_bound S j u _

end LinearTest.Framing.Tower
