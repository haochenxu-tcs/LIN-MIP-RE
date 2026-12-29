import LinearTest.RepairSource
import LinearTest.StarGeometry

/-! # Original coordinates and exact sizes of directed panels

The input refers only to the unpruned flags. The two direction keys of
an original star distinguish its row and line panels. We derive both
cell cardinalities and the vertex geometry used by the pruning lemma. -/
noncomputable section
namespace LinearTest.Repair.Source
open Finset Star Flags Pruning
open scoped BigOperators Classical
variable {p m : ℕ} [Fact p.Prime] (A : Source p)

abbrev idx (v : A.V) (b : Bool) (w : W (A.U v) p) : A.F :=
  ((A.C v).index (b,w)).val

def plus : A.F → Bool := A.evaluate (fun _ b _ => b)
def sign (i : A.F) : ℝ := if A.plus i then 1 else -1

def loc (v : A.V) (i : A.F) : W (A.U v) p :=
  if h : A.H.base i = v then ((A.C v).index.symm ⟨i,A.H.mem_star.mpr h⟩).2 else 0

variable (v : A.V) (b : Bool) (w : W (A.U v) p)
theorem idx_at : A.H.base (A.idx v b w) = v := A.H.mem_star.mp ((A.C v).index (b,w)).property
theorem idx_flip : A.H.flip (A.idx v b w) = A.idx v (!b) w := (A.C v).flip b w
theorem plus_at : A.plus (A.idx v b w) = b := A.evaluate_at (fun _ d _ => d) v b w
theorem loc_at : A.loc v (A.idx v b w) = w := by
  rw [loc,dif_pos (A.idx_at v b w)]
  exact congrArg Prod.snd ((A.C v).index.symm_apply_apply (b,w))

theorem index_surj {i : A.F} (h : A.H.base i = v) :
    ∃ (d : Bool) (z : W (A.U v) p), A.idx v d z = i := by
  obtain ⟨⟨d,z⟩,he⟩ := (A.C v).index.surjective ⟨i,A.H.mem_star.mpr h⟩
  exact ⟨d,z,congrArg Subtype.val he⟩

theorem loc_index {i : A.F} (h : A.H.base i = v) :
    A.idx v (A.plus i) (A.loc v i) = i := by
  obtain ⟨d,z,rfl⟩ := A.index_surj v h
  rw [A.plus_at,A.loc_at]

theorem loc_flip {i : A.F} (h : A.H.base i = v) :
    A.loc v (A.H.flip i) = A.loc v i := by
  obtain ⟨d,z,rfl⟩ := A.index_surj v h
  rw [A.idx_flip,A.loc_at,A.loc_at]

theorem sign_flip (i : A.F) : A.sign (A.H.flip i) = -A.sign i := by
  let x := A.H.base i
  have hh : A.H.base i = x := rfl
  obtain ⟨d,z,h⟩ := A.index_surj x hh
  rw [← h]
  rw [A.idx_flip]
  cases d <;> simp [sign,A.plus_at]

theorem sign_sq (i : A.F) : (A.sign i)^2 = 1 := by
  unfold sign
  split <;> norm_num

theorem flip_ne (i : A.F) : A.H.flip i ≠ i := by
  intro h
  have e := A.sign_flip i
  rw [h] at e
  have he : A.sign i = 0 := by linarith
  have hs := A.sign_sq i
  rw [he] at hs
  norm_num at hs

theorem pos {i : A.F} : A.sign i = 1 ↔ A.plus i = true := by
  unfold sign
  split <;> simp_all
  norm_num
theorem neg {i : A.F} : A.sign i ≠ 1 ↔ A.plus i = false := by
  simp [A.pos]

theorem same {x y : A.F} (h : A.sign x = A.sign y) : A.plus x = A.plus y := by
  by_cases hx : A.sign x = 1
  · rw [A.pos.mp hx,A.pos.mp (h.symm.trans hx)]
  · rw [A.neg.mp hx,A.neg.mp (fun hy => hx (h.trans hy))]

/-- The label of each panel orbit determines the transverse coordinates
in the corresponding full star. -/
structure Labels (m : ℕ) : Prop where
  dim : ∀ v, p ≤ Fintype.card (A.U v) ∧ Fintype.card (A.U v) ≤ p^m
  side : ∀ i j, A.H.edge i = A.H.edge j → A.sign i = A.sign j
  row : ∀ v x y, A.H.edge (A.idx v true x) = A.H.edge (A.idx v true y) →
    rkey p (A.U v) x = rkey p (A.U v) y
  line : ∀ v x y, A.H.edge (A.idx v false x) = A.H.edge (A.idx v false y) →
    lkey p (A.U v) x = lkey p (A.U v) y

namespace Labels
variable {A} (B : A.Labels m)
include B

theorem geometry (v : A.V) : A.H.Geometry v m p := by
  refine ⟨A.U v,inferInstance,inferInstance,inferInstance,A.C v,
    (B.dim v).1,(B.dim v).2,?_,?_⟩
  · exact fun x y h => congrArg Prod.fst (B.row v x y h)
  · exact fun x y h => congrArg (fun z : A.U v × A.U v => z.1) (B.line v x y h)

theorem bound (v : A.V) : Fintype.card (W (A.U v) p) ≤ p^m * (p * p^m) := by
  simp only [Fintype.card_prod,ZMod.card]
  exact Nat.mul_le_mul (B.dim v).2 (Nat.mul_le_mul_left _ (B.dim v).2)

theorem rows (v : A.V) (x y : W (A.U v) p) :
    A.H.edge (A.idx v true x) = A.H.edge (A.idx v true y) ↔
      rkey p (A.U v) x = rkey p (A.U v) y := by
  refine ⟨B.row v x y,fun h => ?_⟩
  have he : Star.row (x.1-y.1) y = x := Prod.ext (by simp only [Star.row]; abel) h.symm
  exact (congrArg (fun z => A.H.edge (A.idx v true z)) he.symm).trans ((A.C v).rows _ y)

theorem lines (v : A.V) (x y : W (A.U v) p) :
    A.H.edge (A.idx v false x) = A.H.edge (A.idx v false y) ↔
      lkey p (A.U v) x = lkey p (A.U v) y := by
  refine ⟨B.line v x y,fun h => ?_⟩
  have he : Star.line (x.2.1-y.2.1) y = x := by
    have he₁ : x.1 = y.1 := congrArg (fun z : A.U v × A.U v => z.1) h
    have he₂ : x.2.2-x.2.1 • x.1 = y.2.2-y.2.1 • y.1 := congrArg Prod.snd h
    rw [he₁] at he₂
    refine Prod.ext he₁.symm (Prod.ext (by simp only [Star.line]; abel) ?_)
    simp only [Star.line,sub_smul]
    have e := sub_eq_iff_eq_add.mp he₂
    rw [e]
    abel
  exact (congrArg (fun z => A.H.edge (A.idx v false z)) he.symm).trans ((A.C v).lines _ y)

end Labels
end LinearTest.Repair.Source
