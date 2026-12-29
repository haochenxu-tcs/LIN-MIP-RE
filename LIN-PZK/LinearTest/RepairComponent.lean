import LinearTest.RepairPanel
import LinearTest.StarChart

/-!
# P Theorem 4.2, conclusion on one retained connected component

The vertex charts can have different dimensions. The assumptions are
about incidences, the surviving masks, and identification of the panel
and vertex coordinate systems. The proof derives both local distances,
local agreement and the spectral inequality before applying the weighted
terminal improvement argument. It does not address the preceding
asymptotic pruning step.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star Chart
open scoped BigOperators Classical

variable {F V E T : Type} [Fintype F] (G : Flags F V E T)
variable {p : ℕ} [Fact p.Prime] {γ η : ℝ}
variable {L : V → Submodule (ZMod p) (T → ZMod p)} {P : E → Submodule (ZMod p) (T → ZMod p)}

/-- The stars are punctured mixed Heisenberg stars with the indicated codes.
The two orientations of an edge specify the same restricted submodule. -/
def Atlas (L : V → Submodule (ZMod p) (T → ZMod p)) (P : E → Submodule (ZMod p) (T → ZMod p))
    (η : ℝ) : Prop :=
  (∀ i, P (G.edge (G.swap i)) = P (G.edge i)) ∧
  ∀ v, ∃ (U : Type) (_ : AddCommGroup U) (_ : Module (ZMod p) U) (_ : Fintype U)
      (C : G.Chart v p U),
    C.Dense ∧ C.LargePanels ∧ C.VertexModel L ∧ C.PanelModel P ∧
      Keeps row C.m η ∧ Keeps line C.m η

theorem local_estimates (h : G.Atlas L P η) (hp : 12 < p)
    (hg : 0 < γ) (hg' : 1/(p:ℝ) ≤ γ^2) (he : 0 ≤ η) (he' : η < 1) :
    G.Upper (beta γ η) ∧ G.Compatible L P ∧ G.VertexDistance L ∧
    G.PanelDistance P ∧ G.LocalAgreement L P tol := by
  have h₁ (i : F) : L (G.base i) ≤ P (G.edge i) := by
    obtain ⟨U,add,modu,fin,C,_,_,hv,hp,_⟩ := h.2 (G.base i)
    exact C.covers hv hp i (G.mem_star.mpr rfl)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨U,add,modu,fin,C,hd,_,_,_,hr,hl⟩ := h.2 v
    exact C.upper hg hg' he he' (C.dense_pos hd) hr hl
  · intro i
    exact ⟨h₁ i,by rw [← h.1 i];exact h₁ (G.swap i)⟩
  · intro v
    obtain ⟨U,add,modu,fin,C,hd,_,hv,_⟩ := h.2 v
    exact C.vertex_distance hp hd hv
  · rintro e a ha ⟨i,rfl,hn⟩
    obtain ⟨U,add,modu,fin,C,_,hs,_,he,_⟩ := h.2 (G.base i)
    exact C.panel_distance hp hs he i (G.mem_star.mpr rfl) a ha hn
  · intro v
    obtain ⟨U,add,modu,fin,C,hd,_,hv,he,_⟩ := h.2 v
    exact C.local_agreement hp hd hv he

def Six := ∀ t, (univ.filter fun i => G.tri i = t).card = 6

variable [Fintype T]

omit [Fact p.Prime] in
theorem triangle_sum (hs : G.Six) (f : T → ℝ) :
    (∑ i, f (G.tri i)) = 6 * ∑ t, f t := by
  rw [← sum_fiberwise univ G.tri (fun i => f (G.tri i)),mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sum_congr rfl (show ∀ i ∈ univ.filter (fun i => G.tri i = t), f (G.tri i) = f t from
    fun i hi => congrArg f (mem_filter.mp hi).2),sum_const,hs]
  simp

theorem triangle_mean (hs : G.Six) (f : T → ℝ) : (𝔼 i, f (G.tri i)) = 𝔼 t, f t := by
  have hh : (Fintype.card F : ℝ) = 6 * Fintype.card T := by
    simpa using G.triangle_sum hs (fun _ => 1)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,G.triangle_sum hs,hh,
    mul_div_mul_left _ _ (by norm_num : (6:ℝ) ≠ 0)]

variable [Fintype V] [Fintype E] [Nonempty F]

/-- Quantitative distance and correction for the actual triangle words.
The input error is the vertex test rejection probability in corner measure. -/
theorem component (h : G.Atlas L P η) (hp : 12 < p)
    (hg : 0 < γ) (hg' : 1/(p:ℝ) ≤ γ^2) (he : 0 ≤ η) (he' : η < 1)
    (hb : 0 ≤ beta γ η) (hb' : beta γ η < 1/16)
    (hgap : 2*(beta γ η/(1-beta γ η)) + beta γ η < tol/256)
    (hf : G.Full) (hs : G.Six) (hc : G.Connected) {B : ℕ} (hbnd : ∀ v, (G.star v).card ≤ B) :
    (∀ f ∈ G.code L, f ≠ 0 →
      (1/2) * (1/2 - beta γ η/(1-beta γ η)) ≤ 𝔼 t, ind (f t ≠ 0)) ∧
    (∀ f, G.reject L f < tol/1024 →
      ∃ g ∈ G.code L, (𝔼 t, ind (g t ≠ f t)) ≤ (1 + 2*(B:ℝ)) * G.reject L f) := by
  obtain ⟨hu,hcomp,hv,hd,ha⟩ := G.local_estimates h hp hg hg' he he'
  constructor
  · intro f hm hn
    have ht := G.distance hf hu hc hb (by linarith only [hb']) hv hm hn
    rwa [G.triangle_mean hs (fun t => ind (f t ≠ 0))] at ht
  · intro f hrej
    obtain ⟨g,hm,ht⟩ := G.testability hf hu hc hb hb' (by norm_num [tol]) hgap
      hd hcomp ha hbnd f hrej
    exact ⟨g,hm,by rwa [G.triangle_mean hs (fun t => ind (g t ≠ f t))] at ht⟩

end LinearTest.Repair.Flags
