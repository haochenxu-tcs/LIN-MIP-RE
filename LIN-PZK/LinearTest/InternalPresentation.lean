import LinearTest.InternalFixed
import Mathlib.GroupTheory.PresentedGroup

/-! # From sampled relator equalities to a group in the tracial quotient

A pair of words imposes equality in the ordinary group presentation.
The normal-closure argument works for arbitrary families of relations
that hold individually in the limit, with no uniform word length bound.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter Words Atom
open scoped Matrix Topology

variable {J : Type} {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {l : Filter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ}

abbrev Equations (J : Type) := Set (List (J × Bool) × List (J × Bool))

def relators (P : Equations J) : Set (FreeGroup J) :=
  (fun r => FreeGroup.mk r.1 * (FreeGroup.mk r.2)⁻¹) '' P

abbrev Presented (P : Equations J) := PresentedGroup (relators P)

theorem countable_presented [Countable J] (P : Equations J) : Countable (Presented P) := by
  have hs : Function.Surjective (FreeGroup.mk (α:=J)) := by
    rintro ⟨a⟩
    exact ⟨a,rfl⟩
  letI : Countable (FreeGroup J) := hs.countable
  exact (PresentedGroup.mk_surjective (relators P)).countable

def Solves (l : Filter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ)
    (P : Equations J) : Prop :=
  ∀ r ∈ P, Tendsto (fun i => HS.dist₂ (word (orient (fun j => u j i)) r.1)
    (word (orient (fun j => u j i)) r.2)) l (𝓝 0)

def eval (u : J → ∀ i, unitaryGroup (X i) ℂ) (i : ℕ) :
    FreeGroup J →* unitaryGroup (X i) ℂ :=
  FreeGroup.lift (fun j => u j i)

theorem eval_mk (i : ℕ) (w : List (J × Bool)) :
    eval u i (FreeGroup.mk w) = word (orient (fun j => u j i)) w := by
  rw [eval,FreeGroup.lift.mk]
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨j,b⟩
    cases b <;> simp only [List.map_cons,List.prod_cons,ih,word] <;> rfl

def trivialWords (l : Filter ℕ) (u : J → ∀ i, unitaryGroup (X i) ℂ) :
    Subgroup (FreeGroup J) where
  carrier := {w | Tendsto (fun i => HS.dist₂ (eval u i w) 1) l (𝓝 0)}
  one_mem' := by
    simp only [Set.mem_setOf_eq,map_one,HS.invariant.self]
    exact tendsto_const_nhds
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq,map_mul] at *
    have ht := ha.add hb
    rw [zero_add] at ht
    refine squeeze_zero (fun i => HS.invariant.nonneg _ _) ?_ ht
    intro i
    simpa only [one_mul] using HS.invariant.mul (eval u i a) (eval u i b) 1 1
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq,map_inv] at *
    exact ha.congr' (Eventually.of_forall fun i => by
      simpa only [inv_one] using (HS.invariant.inv (eval u i a) 1).symm)

instance trivialWords_normal : (trivialWords l u).Normal where
  conj_mem a ha g := by
    change Tendsto (fun i => HS.dist₂ (eval u i a) 1) l (𝓝 0) at ha
    change Tendsto (fun i => HS.dist₂ (eval u i (g*a*g⁻¹)) 1) l (𝓝 0)
    refine ha.congr' (Eventually.of_forall fun i => ?_)
    change _ = HS.dist₂ (eval u i (g*a*g⁻¹)) 1
    rw [map_mul,map_mul,map_inv,← HS.invariant.right (eval u i g) (_ * _ * _),
      inv_mul_cancel_right,one_mul,← HS.invariant.left (eval u i g) (eval u i a),mul_one]

theorem trivialWords_iff (a b : FreeGroup J) :
    a * b⁻¹ ∈ trivialWords l u ↔
      Tendsto (fun i => HS.dist₂ (eval u i a) (eval u i b)) l (𝓝 0) := by
  change Tendsto (fun i => HS.dist₂ (eval u i (a*b⁻¹)) 1) l (𝓝 0) ↔ _
  have he (i : ℕ) : HS.dist₂ (eval u i (a*b⁻¹)) 1 = HS.dist₂ (eval u i a) (eval u i b) := by
    rw [map_mul,map_inv,← HS.invariant.right (eval u i b),inv_mul_cancel_right,one_mul]
  simp_rw [he]

variable {P : Equations J}

theorem Solves.equal (h : Solves l u P) {a b : FreeGroup J}
    (he : PresentedGroup.mk (relators P) a = PresentedGroup.mk (relators P) b) :
    Tendsto (fun i => HS.dist₂ (eval u i a) (eval u i b)) l (𝓝 0) := by
  have hle : Subgroup.normalClosure (relators P) ≤ trivialWords l u := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r,hr,rfl⟩
    apply (trivialWords_iff _ _).mpr
    simp_rw [eval_mk]
    exact h r hr
  apply (trivialWords_iff a b).mp
  apply hle
  rw [← PresentedGroup.mk_eq_one_iff,map_mul,map_inv,he,mul_inv_cancel]

def representative (g : Presented P) : FreeGroup J :=
  (PresentedGroup.mk_surjective (relators P) g).choose

theorem mk_representative (g : Presented P) :
    PresentedGroup.mk (relators P) (representative g) = g :=
  (PresentedGroup.mk_surjective (relators P) g).choose_spec

def realize (u : J → ∀ i, unitaryGroup (X i) ℂ) (P : Equations J)
    (g : Presented P) (i : ℕ) : unitaryGroup (X i) ℂ :=
  eval u i (representative g)

variable {U : Ultrafilter ℕ}

theorem Solves.multiplicative (h : Solves (U : Filter ℕ) u P) :
    Multiplicative U (realize u P) := by
  intro a b
  have he : PresentedGroup.mk (relators P) (representative (a*b)) =
      PresentedGroup.mk (relators P) (representative a * representative b) := by
    rw [map_mul,mk_representative,mk_representative,mk_representative]
  simpa only [map_mul] using h.equal he

theorem Solves.generator (h : Solves l u P) (j : J) :
    Tendsto (fun i => HS.dist₂ (realize u P (PresentedGroup.of j) i) (u j i)) l (𝓝 0) := by
  have he : PresentedGroup.mk (relators P) (representative (PresentedGroup.of j)) =
      PresentedGroup.mk (relators P) (FreeGroup.of j) := mk_representative _
  simpa only [eval,FreeGroup.lift.of] using h.equal he

theorem Solves.conjugation (h : Solves (U : Filter ℕ) u P) (j : J) (x : Space U X) :
    action h.multiplicative (PresentedGroup.of j) x = conjMap U (u j) x :=
  conjMap_congr (h.generator j) x

end LinearTest.Internal
