import Advance.PacketBuild
import Advance.PacketShift
import Advance.AcrossLower
import Advance.PathBits
/-! Select charts with the *specified* transport groups, simultaneously
on all signal cells, before testing any of the external addresses. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span
variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J)
    (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {h : ℝ} (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) atTop)
    {η : ℝ}

variable {α : ℝ} {ε : ℕ → ℝ} {G : Path.Atlas T} (hG : Path.Regulated G ε)

/-- The link lands in the original cell. The error bound is uniform over
all elements of its prescribed center. -/
def Aligned (i : ℕ) (A : (T.S i).Cell) (t : ℝ) (K : Packet J (Pt (S i).dim) p) : Prop :=
  let M := G.marks hG (onBit σ P C B S) i A
  ∃ (e : M.A ≃* K.A) (u : Fin K.patch.size → (T.S i).Space A),
    (∀ j, K.label j = e (M.z j)) ∧ (∀ x, K.patch.link x = (u x).val) ∧
    (∀ b, (Character.ham (M.V b ∘ u) (u ∘ K.patch.τ (e b)):ℝ) / K.patch.size ≤ t) ∧
    (∀ U, density U ≤ density (u ⁻¹' U) + t) ∧
    ∀ U, density (u ⁻¹' U) ≤ density U + t

variable {ℓ : ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hc : phiC r p J ⊆ C) {δ : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)
    (hT : Survey σ P C B S T η)

include hs hc hp hT in
theorem aligned_along (hα : 0 < α)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (A : ∀ n, Lit σ P C B S T α (f n))
    {t : ℝ} (ht : 0 < t) :
    ∃ n K, LocalBound σ P C B S T η α (f n) (A n) t K ∧
      Aligned σ P C B S T hG (f n) (A n).val t K := by
  let U := fun n => (A n).val
  let M := pathMarks σ P C B hG U
  obtain ⟨q,D,hb⟩ := pathBitReady σ P C B ℓ hs hc hT.2.1 hG hT.1 hf U
  obtain ⟨F,E,g,he,hv,hd,hg,hr,_⟩ :=
    core_color σ P C B ℓ hs hc hT.2.1 hp hT.1 hf U D hT.2.2.1
  have hpos := survey_distance σ P C B S T hT
  let v : ∀ n, Cell T f U (n+q) ↪ Pt (S (f (n+q))).dim := fun _ =>
    Function.Embedding.subtype _
  let w := fun n => ⇑(v n)
  let K : ∀ n, Packet J (Pt (S (f (n+q))).dim) p := fun n =>
    ⟨(M (n+q)).A,inferInstance,inferInstance,D.chart E w g n,(M (n+q)).z⟩
  have hsg : ∀ᶠ n in atTop, 0 < (E n).size ∧ g n ≠ 0 := by
    filter_upwards [D.signal_gap E hv hd F g hg hr hpos hα] with n hn
    rcases hn with hn | hn
    · have ht' := hn.1
      simp only [he] at ht'
      exact False.elim (not_le.mpr ht' (A (n+q)).property)
    · exact hn.2
  have ho := (D.overlap_limit E hv hd v g).eventually_lt_const ht
  have hh := D.repair_limit E hv hd w g F (fun n => field σ P C B S (f (n+q))) he hr
  have hl : ∀ᶠ n in atTop, ∀ j, (K n).shift (onBit σ P C B S (f (n+q))) j ≤ t := by
    refine eventually_all.mpr fun j => ?_
    have ht' := D.shift_limit E hv hd w g
      (fun n => ⇑(onBit σ P C B S (f (n+q)) j)) (fun n => (M (n+q)).z j) (hb j)
    exact (ht'.eventually_lt_const ht).mono fun _ h => h.le
  have h₀ := (D.shifts_all E hv hd ht).and ((D.lower_all E hv hd ht).and (D.upper_all E hv hd ht))
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (hsg.and ((D.coverage E hv hd v).and
    ((hh.eventually_lt_const ht).and (hl.and (ho.and h₀))))).exists
  refine ⟨n+q,K n,⟨(M (n+q)).square,h₁.1,(hv n).distance,(hv n).inv,(hv n).min,
    hg n,h₁.2,fun i => (D.view E n i).property,?_,h₃.le,h₄,h₅.le⟩,MulEquiv.refl _,D.view E n,fun _ => rfl,fun _ => rfl,h₆⟩
  intro z
  by_cases hz : z ∈ (A (n+q)).val.val
  · rw [if_pos hz]
    exact h₂ z
  · rw [if_neg hz]
    haveI : Nonempty (Fin (K n).patch.size) := Fin.pos_iff_nonempty.mp h₁.1
    apply expect_le univ_nonempty
    intro i _
    rw [if_neg (show (K n).patch.link i ≠ z from fun e => hz
      (e ▸ (show (K n).patch.link i ∈ (A (n+q)).val.val from (D.view E n i).property)))]

include hs hc hp hT in
theorem aligned_uniform (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in atTop, ∀ A : Lit σ P C B S T α i, ∃ K,
      LocalBound σ P C B S T η α i A t K ∧ Aligned σ P C B S T hG i A.val t K :=
  cofinal_all _ (fun f hf A => aligned_along σ P C B S T hG hs hc hp hT hα f hf A ht)

end LinearTest.Hon.FiniteImage
