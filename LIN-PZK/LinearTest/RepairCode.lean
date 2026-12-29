import LinearTest.RepairLocal

/-!
# Repair to the linear code of a retained component, P Theorem 4.2

The hypotheses concern the ordered incidence complex, the one-sided
link inequality, and its local codes. There is no global testability
or global distance hypothesis. The comparison uses flag measure,
which pushes forward to triangle measure when each triangle has the
same number of flags.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset
open scoped Classical BigOperators

variable {F V E T K : Type} (G : Flags F V E T)

/-- Every triangle has a flag, with exactly its three vertices represented. -/
def Full : Prop :=
  Function.Surjective G.tri ∧
    ∀ i j, G.tri i = G.tri j →
      G.base j = G.base i ∨ G.base j = G.head i ∨ G.base j = G.head (G.flip i)

def matched (z : V → T → K) (f : T → K) := ∀ i, z (G.base i) (G.tri i) = f (G.tri i)

theorem glue (hf : G.Full) (z : V → T → K)
    (h : ∀ i, z (G.base i) (G.tri i) = z (G.head i) (G.tri i)) :
    ∃ f, G.matched z f := by
  obtain ⟨r,hr⟩ := Function.surjective_iff_hasRightInverse.mp hf.1
  refine ⟨fun t => z (G.base (r t)) t,?_⟩
  intro i
  change _ = z (G.base (r (G.tri i))) (G.tri i)
  rcases hf.2 i (r (G.tri i)) (hr _).symm with he|he|he
  · rw [he]
  · rw [he,h]
  · rw [he]
    simpa only [G.tri_flip,G.base_flip] using h (G.flip i)

variable [Field K] {L : V → Submodule K (T → K)} {P : E → Submodule K (T → K)}

def code (L : V → Submodule K (T → K)) : Submodule K (T → K) where
  carrier := {f | ∃ z, Valid L z ∧ G.matched z f}
  zero_mem' := ⟨0,fun v => (L v).zero_mem,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨z,hz,hf⟩ ⟨y,hy,hg⟩
    refine ⟨z+y,fun v => (L v).add_mem (hz v) (hy v),?_⟩
    intro i
    simp only [Pi.add_apply,hf i,hg i]
  smul_mem' := by
    rintro r f ⟨z,hz,hf⟩
    refine ⟨r • z,fun v => (L v).smul_mem r (hz v),?_⟩
    intro i
    simp only [Pi.smul_apply,hf i]

/-- Pullback stability, in particular for the commuting action. -/
theorem pullback_mem (σ : V → V) (π : T → T)
    (hf : ∀ i, ∃ j, G.base j = σ (G.base i) ∧ G.tri j = π (G.tri i))
    (hl : ∀ v a, a ∈ L (σ v) → a ∘ π ∈ L v)
    {f : T → K} (h : f ∈ G.code L) : f ∘ π ∈ G.code L := by
  obtain ⟨z,hz,hm⟩ := h
  refine ⟨fun v => z (σ v) ∘ π,fun v => hl v _ (hz _),?_⟩
  intro i
  obtain ⟨j,hj,hj'⟩ := hf i
  simpa only [hj,hj',Function.comp_apply] using hm j

variable [Fintype F]

theorem zero_glue (hf : G.Full) {z : V → T → K} (hz : Valid L z)
    (h : (𝔼 i, G.bad z i) = 0) : ∃ f ∈ G.code L, G.matched z f := by
  have hp (i : F) : z (G.base i) (G.tri i) = z (G.head i) (G.tri i) := by
    haveI : Nonempty F := ⟨i⟩
    rw [Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at h
    have hs := h.resolve_right (by positivity)
    have hb := (sum_eq_zero_iff_of_nonneg (fun j _ => (G.bad_mem z j).1)).mp hs i (mem_univ _)
    by_contra hi
    rw [G.disagree_one hi] at hb
    exact one_ne_zero hb
  obtain ⟨f,hm⟩ := G.glue hf z hp
  exact ⟨f,⟨z,hz,hm⟩,hm⟩

variable [Fintype V] [Fintype E] [Nonempty F] {β ξ : ℝ}

theorem repair (hf : G.Full) (hu : G.Upper β) (hc : G.Connected)
    (hb : 0 ≤ β) (hb' : β < 1/16)
    (hξ : 0 < ξ) (hξ' : 2*(β/(1-β)) + β < ξ/256)
    (hd : G.PanelDistance P) (hp : G.Compatible L P) (ha : G.LocalAgreement L P ξ)
    {B : ℕ} (hbnd : ∀ v, (G.star v).card ≤ B)
    (z : V → T → K) (hz : Valid L z) (hs : (𝔼 i, G.bad z i) < ξ/512)
    (f : T → K) :
    ∃ g ∈ G.code L,
      (𝔼 i, ind (g (G.tri i) ≠ f (G.tri i))) ≤
      (𝔼 i, G.mismatch z f i) + (B:ℝ) * (𝔼 i, G.bad z i) := by
  obtain ⟨y,hy,ho,hle,hcost⟩ := G.optimize hbnd f z hz
  have hy' : (𝔼 i, G.bad y i) < ξ/512 := by
    apply lt_of_le_of_lt _ hs
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← G.count_eq,← G.count_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have hz' := G.zero_potential hu hc hb hb' hξ hξ' _ (G.panel_bad y) (G.bad_mem y)
    (G.joint_distance hd hp hy) (G.neighbor_control hp ha hy ho) hy'
  obtain ⟨g,hg,hm⟩ := G.zero_glue hf hy hz'
  refine ⟨g,hg,?_⟩
  simp only [mismatch,hm _,G.count_eq] at hcost
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hcost (by positivity)

end LinearTest.Repair.Flags
