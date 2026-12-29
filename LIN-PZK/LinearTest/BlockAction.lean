import LinearTest.Realization
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Linear interpretation of the two parity doublings

Choose a weight q on the original vector space V invariant under the given
representation. For a complex Hilbert space q may be the squared norm.
The linear maps below preserve the sum of q over all the summands, including
those introduced for the two parity gadgets.
-/

namespace LinearTest.Parity

open Words Gadgets

variable {G I F 𝕜 V : Type*} [Group G] [Group F] [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V]

section Blocks

variable (ρ : G →* (V ≃ₗ[𝕜] V))

/-- Apply the nonzero block in each of the two rows. -/
def act (a : Block G) (v : V × V) : V × V :=
  if a.flip then (ρ a.top v.2, ρ a.bottom v.1) else (ρ a.top v.1, ρ a.bottom v.2)

theorem act_one (v : V × V) : act ρ 1 v = v := by
  change (ρ 1 v.1, ρ 1 v.2) = v
  rw [map_one]
  rfl

theorem act_mul (a b : Block G) (v : V × V) :
    act ρ (a * b) v = act ρ a (act ρ b v) := by
  change act ρ (Block.times a b) v = _
  rcases a with ⟨a,b₀,s⟩
  rcases b with ⟨c,d,t⟩
  cases s <;> cases t <;> simp [act, Block.times, map_mul, LinearEquiv.mul_apply]

/-- The block action as a representation on the double direct sum. -/
def double : Block G →* ((V × V) ≃ₗ[𝕜] (V × V)) where
  toFun a :=
    { toFun := act ρ a
      invFun := act ρ a⁻¹
      left_inv := fun v => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun v => by rw [← act_mul, mul_inv_cancel, act_one]
      map_add' := by
        intro x y
        cases h : a.flip <;> simp [act, h, map_add]
      map_smul' := by
        intro c x
        cases h : a.flip <;> simp [act, h, map_smul] }
  map_one' := LinearEquiv.ext (act_one ρ)
  map_mul' a b := LinearEquiv.ext (act_mul ρ a b)

noncomputable def weight (q : V → ℝ) (v : V × V) : ℝ := q v.1 + q v.2

theorem double_preserves (q : V → ℝ) (hq : ∀ g x, q (ρ g x) = q x)
    (a : Block G) (v : V × V) : weight q (double ρ a v) = weight q v := by
  change weight q (act ρ a v) = _
  cases h : a.flip <;> simp [weight, act, h, hq, add_comm]

abbrev Four (V : Type*) := (V × V) × (V × V)

theorem twice_diagonal (g : G) (v : Four V) :
    double (double ρ) (embed g) v =
      ((ρ g v.1.1, ρ g v.1.2), (ρ g v.2.1, ρ g v.2.2)) := rfl

end Blocks

/-- Linear automorphisms preserving the specified weight. -/
def preservers (𝕜 : Type*) [Field 𝕜] [Module 𝕜 V] (q : V → ℝ) :
    Subgroup (V ≃ₗ[𝕜] V) where
  carrier := {a | ∀ x, q (a x) = q x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹ x)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel] at h
    exact h.symm

def restrictRef (S : Subgroup G) (a : Ref G) (ha : a.x ∈ S) : Ref S :=
  ⟨⟨a.x, ha⟩, Subtype.ext a.sq⟩

/-- Pass to a subgroup containing the native inputs and P,Q,Z.
The other two intermediate letters are forced to lie in it. -/
def restrict (S : Subgroup G) (A : Native I G)
    (hy : ∀ i, (A.Y i).x ∈ S) (hz : ∀ i, (A.Z i).x ∈ S)
    (hp : A.P.x ∈ S) (hq : A.Q.x ∈ S) : Native I S where
  Y i := restrictRef S _ (hy i)
  Z i := restrictRef S _ (hz i)
  X i := restrictRef S (A.X i) (by
    rw [(A.row i).first]
    exact S.mul_mem (hy i) (hz i))
  K i := restrictRef S (A.K i) (by
    rw [← A.first i, conj]
    exact S.mul_mem (S.mul_mem hq (hz i)) (S.inv_mem hq))
  P := restrictRef S _ hp
  Q := restrictRef S _ hq
  row i := ⟨Subtype.ext (A.row i).x2, Subtype.ext (A.row i).y2,
    Subtype.ext (A.row i).z2, Subtype.ext (A.row i).prod⟩
  comm i j := Subtype.ext (A.comm i j)
  first i := Subtype.ext (A.first i)
  second i := Subtype.ext (A.second i)

section Realization

variable [Fintype F] (π : F →* (V ≃ₗ[𝕜] V)) (q : V → ℝ)
    (hq : ∀ g v, q (π g v) = q v) (g : I → F) (hg : ∀ i, g i * g i = 1)

noncomputable abbrev OnSum (𝕜 F : Type*) [Field 𝕜] [Module 𝕜 V] [Fintype F] (q : V → ℝ) :=
  preservers 𝕜 (energy (F := F) q)

/-- Concrete interpretation of both block doublings. -/
noncomputable def interpret (𝕜 F : Type*) [Field 𝕜] [Module 𝕜 V] [Fintype F] (q : V → ℝ) :
    Twice (OnSum 𝕜 F q) →* (Four (F → V) ≃ₗ[𝕜] Four (F → V)) :=
  double (double (OnSum 𝕜 F q).subtype)

omit [Group F] in
theorem interpret_preserves (a : Twice (OnSum 𝕜 F q)) (v : Four (F → V)) :
    weight (weight (energy q)) (interpret 𝕜 F q a v) = weight (weight (energy q)) v :=
  double_preserves _ _ (double_preserves (OnSum 𝕜 F q).subtype _
    (fun x y => x.property y)) a v

noncomputable def onSumModel : Native I (OnSum 𝕜 F q) :=
  restrict _ (nativeModel π g hg)
    (fun i x => (preserves_energy π q hq (g i) x).1)
    (fun i x => (preserves_energy π q hq (g i) x).2.1)
    (fun x => (preserves_energy π q hq 1 x).2.2.2.1)
    (fun x => (preserves_energy π q hq 1 x).2.2.2.2)

include hq hg in
/-- Every assigned variable acts by a weight-preserving linear automorphism.
The shared native letter acts by copies of the specified input action,
including on any letter pinned to negative identity. Every expanded triple
for every trivial word has product identity and consists of involutions. -/
theorem isometric :
    ∃ A : Global I (Twice (OnSum 𝕜 F q)),
      (∀ i (v : Four (F → V)), interpret 𝕜 F q (A.Y i).x v =
        ((copies (π (g i)) v.1.1, copies (π (g i)) v.1.2),
        (copies (π (g i)) v.2.1, copies (π (g i)) v.2.2))) ∧
      (∀ i, (∀ x, π (g i) x = -x) → ∀ v, interpret 𝕜 F q (A.Y i).x v = -v) ∧
      ∀ w : List I, word g w = 1 →
        ∃ B : Local (Twice (OnSum 𝕜 F q)),
          B.p.v 0 = A.P ∧ B.p.v w.length = A.P ∧ B.q.v 0 = A.Q ∧ B.q.v w.length = A.Q ∧
          ∀ r ∈ rows A B w, Row (interpret 𝕜 F q r.1)
            (interpret 𝕜 F q r.2.1) (interpret 𝕜 F q r.2.2) := by
  let N := onSumModel π q hq g hg
  refine ⟨globalLift N, fun _ _ => rfl, ?_, ?_⟩
  · intro i hi v
    have hc (x : F → V) : copies (π (g i)) x = -x := by
      funext t
      exact hi (x t)
    change ((copies (π (g i)) v.1.1, copies (π (g i)) v.1.2),
      (copies (π (g i)) v.2.1, copies (π (g i)) v.2.2)) = -v
    rw [hc, hc, hc, hc]
    rfl
  · intro w hw
    have hz : word (fun i => (N.Z i).x) w = 1 := by
      apply Subtype.ext
      change (OnSum 𝕜 F q).subtype (word (fun i => (N.Z i).x) w) = 1
      rw [← word_map]
      change word (fun i => regular (𝕜 := 𝕜) (V := V) (g i)) w = 1
      rw [word_map, hw, map_one]
    obtain ⟨B, bp, bp', bq, bq', hB⟩ := rows_for_word N w hz
    exact ⟨B, bp, bp', bq, bq', fun r hr => (hB r hr).map (interpret 𝕜 F q)⟩

end Realization
end LinearTest.Parity
