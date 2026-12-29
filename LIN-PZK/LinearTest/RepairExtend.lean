import LinearTest.RepairChart

/-! # Filling deleted panels and extending the surviving panel views. -/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star
open scoped BigOperators Classical

/-- Select one legal extension for each panel key, using zero on missing panels. -/
theorem extend_keys {F D Ω K : Type} [Zero K] (θ : F → Ω) (k : Ω → D)
    (s : F → Prop) (Z : F → K) (A : (Ω → K) → Prop) (h₀ : A 0)
    (hex : ∀ i, s i → ∃ f, A f ∧ ∀ j, s j → k (θ j) = k (θ i) → f (θ j) = Z j) :
    ∃ y : D → Ω → K, (∀ d, A (y d)) ∧ ∀ i, s i → y (k (θ i)) (θ i) = Z i := by
  have h (d : D) : ∃ f, A f ∧ ∀ j, s j → k (θ j) = d → f (θ j) = Z j := by
    by_cases he : ∃ i, s i ∧ k (θ i) = d
    · obtain ⟨i,hi,rfl⟩ := he
      exact hex i hi
    · exact ⟨0,h₀,fun j hj heq => (he ⟨j,hj,heq⟩).elim⟩
  choose y hy h' using h
  exact ⟨y,hy,fun i hi => h' _ i hi rfl⟩

variable {F V E T : Type} [Fintype F] {G : Flags F V E T}
variable {v : V} {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U]
  [Module (ZMod p) U] [Fintype U]

namespace Chart
variable (C : G.Chart v p U)
variable {L : V → Submodule (ZMod p) (T → ZMod p)} {P : E → Submodule (ZMod p) (T → ZMod p)}

/-- The vertex code is the restriction of the full mixed star code.
Equality of restrictions does not constrain coordinates outside the star. -/
def VertexModel (L : V → Submodule (ZMod p) (T → ZMod p)) : Prop :=
  ∀ a, a ∈ L v ↔ ∃ Q, Row Q ∧ Line Q ∧ ∀ i ∈ G.star v, Q (C.θ i) = a (G.tri i)

/-- On either side the edge code is the restricted affine code. -/
def PanelModel (P : E → Submodule (ZMod p) (T → ZMod p)) : Prop :=
  ∀ i ∈ G.star v, ∀ a, a ∈ P (G.edge i) ↔
    ∃ X : W U p → ZMod p, (if G.side i = 1 then Row X else Line X) ∧
      ∀ j, G.edge j = G.edge i → X (C.θ j) = a (G.tri j)

theorem covers (hl : C.VertexModel L) (hp : C.PanelModel P) (i : F) (hi : i ∈ G.star v) :
    L v ≤ P (G.edge i) := by
  intro a ha
  obtain ⟨Q,hr,hq,he⟩ := (hl a).mp ha
  exact (hp i hi a).mpr ⟨Q,by split <;> assumption,
    fun j hj => he _ (G.mem_star.mpr ((G.edge_base hj).trans (G.mem_star.mp hi)))⟩

theorem fill (hp : C.PanelModel P) {Z : F → ZMod p} (hz : G.supplied P v Z) :
    ∃ X Y : W U p → ZMod p, Row X ∧ Line Y ∧
      ∀ i ∈ G.star v, (if G.side i = 1 then X (C.θ i) else Y (C.θ i)) = Z i := by
  have h₁ (i : F) (hi : i ∈ G.star v ∧ G.side i = 1) :
      ∃ X : W U p → ZMod p, Row X ∧ ∀ j, j ∈ G.star v ∧ G.side j = 1 →
        rkey p U (C.θ j) = rkey p U (C.θ i) → X (C.θ j) = Z j := by
    obtain ⟨a,ha,he⟩ := hz i hi.1
    obtain ⟨X,hx,hX⟩ := (hp i hi.1 a).mp ha
    rw [if_pos hi.2] at hx
    refine ⟨X,hx,?_⟩
    intro j hj hh
    have hk := (C.rows j hj.1 i hi.1 hj.2 hi.2).mpr hh
    exact (hX j hk).trans (he j hk)
  have h₂ (i : F) (hi : i ∈ G.star v ∧ G.side i ≠ 1) :
      ∃ Y : W U p → ZMod p, Line Y ∧ ∀ j, j ∈ G.star v ∧ G.side j ≠ 1 →
        lkey p U (C.θ j) = lkey p U (C.θ i) → Y (C.θ j) = Z j := by
    obtain ⟨a,ha,he⟩ := hz i hi.1
    obtain ⟨Y,hy,hY⟩ := (hp i hi.1 a).mp ha
    rw [if_neg hi.2] at hy
    refine ⟨Y,hy,?_⟩
    intro j hj hh
    have hk := (C.lines j hj.1 i hi.1 hj.2 hi.2).mpr hh
    exact (hY j hk).trans (he j hk)
  obtain ⟨x,hx,hx'⟩ := extend_keys C.θ (rkey p U) _ Z Row (by intro a b w;simp) h₁
  obtain ⟨y,hy,hy'⟩ := extend_keys C.θ (lkey p U) _ Z Line (by intro a b w;simp) h₂
  refine ⟨fun w => x (rkey p U w) w,fun w => y (lkey p U w) w,?_,?_,?_⟩
  · intro a b w
    exact hx (rkey p U w) a b w
  · have he (b : ZMod p) (w : W U p) : lkey p U (line b w) = lkey p U w := by
      simp only [line,lkey,add_smul]
      congr 1
      abel
    intro a b w
    simp only [he]
    exact hy (lkey p U w) a b w
  · intro i hi
    split
    · exact hx' i ⟨hi,by assumption⟩
    · exact hy' i ⟨hi,by assumption⟩

theorem edge_row {i j : F} (hi : i ∈ G.star v) (hs : G.side i = 1)
    (hj : G.edge j = G.edge i) : ∃ a, row a (C.θ i) = C.θ j := by
  have hj' := G.mem_star.mpr ((G.edge_base hj).trans (G.mem_star.mp hi))
  have he := (C.rows i hi j hj' hs ((G.side_edge hj).trans hs)).mp hj.symm
  exact ⟨(C.θ j).1 - (C.θ i).1,Prod.ext (add_sub_cancel _ _) he⟩

theorem edge_line {i j : F} (hi : i ∈ G.star v) (hs : G.side i ≠ 1)
    (hj : G.edge j = G.edge i) : ∃ b, line b (C.θ i) = C.θ j := by
  have hj' := G.mem_star.mpr ((G.edge_base hj).trans (G.mem_star.mp hi))
  have he := (C.lines i hi j hj' hs (by rwa [G.side_edge hj])).mp hj.symm
  simp only [lkey,Prod.mk.injEq] at he
  refine ⟨(C.θ j).2.1 - (C.θ i).2.1,Prod.ext he.1 (Prod.ext (add_sub_cancel _ _) ?_)⟩
  change (C.θ i).2.2 + _ • _ = _
  rw [he.1,sub_smul]
  rw [he.1] at he
  calc
    _ = ((C.θ i).2.2 - (C.θ i).2.1 • (C.θ j).1) + (C.θ j).2.1 • (C.θ j).1 := by abel
    _ = _ := by rw [he.2,sub_add_cancel]

end Chart
end LinearTest.Repair.Flags
