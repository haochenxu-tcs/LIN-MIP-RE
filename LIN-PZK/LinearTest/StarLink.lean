import LinearTest.StarSpectral
import LinearTest.LinkAveraging

/-! # Centered inequality for the finite links of a measured model

Only the indexing of the two sides, reversal of orientation, and the
constancy of the neighboring vertex along each panel are required.
Parallel panels are allowed to have the same neighboring vertex.
-/
noncomputable section
namespace LinearTest.LinkAveraging.Link
open Finset Star
open scoped BigOperators Classical

variable {Y : Type} (L : Link Y) {p : ℕ} [Fact p.Prime]
    (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Fintype U]

structure Coords where
  index : Bool × W U p ≃ Fin L.n
  rev : ∀ s w, L.rev (index (s,w)) = index (!s,w)
  row : ∀ a w, L.node (index (true,Star.row a w)) = L.node (index (true,w))
  line : ∀ b w, L.node (index (false,Star.line b w)) = L.node (index (false,w))

variable {L U} (C : Coords L (p := p) U)

theorem Coords.avg (f : Fin L.n → ℝ) :
    (𝔼 i, f i) = ((𝔼 w, f (C.index (true,w))) + (𝔼 w, f (C.index (false,w)))) / 2 := by
  have he := Fintype.expect_equiv C.index (fun z => f (C.index z)) f (fun _ => rfl)
  rw [← he]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Fintype.card_bool,
    Fintype.sum_prod_type,Fintype.sum_bool]
  push_cast
  ring

include C in
theorem Coords.upper {γ : ℝ} (hg : 0 < γ) (hp : 1/(p:ℝ) ≤ γ^2) : L.Upper γ := by
  intro f h
  let X := fun w => f (L.node (C.index (true,w)))
  let Z := fun w => f (L.node (C.index (false,w)))
  have hx : OnRows X := fun a w => congrArg f (C.row a w)
  have hz : OnLines Z := fun b w => congrArg f (C.line b w)
  have hu := Star.upper hg hp hx hz
  rw [mean,C.avg] at h
  rw [pair,moment,C.avg,C.avg (fun i => f (L.node i)^2)]
  simp only [C.rev,Bool.not_true,Bool.not_false]
  change ((𝔼 w, X w * Z w) + (𝔼 w, Z w * X w)) / 2 ≤
    γ * (((𝔼 w, X w ^ 2) + (𝔼 w, Z w ^ 2)) / 2)
  change ((𝔼 w, X w) + (𝔼 w, Z w))/2 = 0 at h
  simp only [mul_comm (Z _)]
  rw [h] at hu
  linarith only [hu]

variable (L) in
def Mixed (γ : ℝ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (U : Type) (_ : AddCommGroup U)
    (_ : Module (ZMod p) U) (_ : Fintype U), 1/(p:ℝ) ≤ γ^2 ∧ Nonempty (Coords L (p:=p) U)

theorem Mixed.upper {γ : ℝ} (h : L.Mixed γ) (hg : 0 < γ) : L.Upper γ := by
  obtain ⟨p,hp,U,ha,hm,hf,hp',⟨C⟩⟩ := h
  exact C.upper hg hp'

end LinearTest.LinkAveraging.Link
