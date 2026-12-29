import Advance.Packet
import Advance.LineOverlap
import Advance.LineSignal
import Advance.BackColor
import Advance.LocalSurvey
/-! Construct actual shifts and positive codewords on the original
point sets, for every cofinal choice of signal cells. -/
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

def field (i : ℕ) := liftColor (S i).dim (S i).f

abbrev Lit (α : ℝ) (i : ℕ) := {A : (T.S i).Cell //
  α ≤ density {x : (T.S i).Space A | field σ P C B S i x.val ≠ 0}}

theorem survey_distance (hs : Survey σ P C B S T η) : 0 < distance r p J η := by
  obtain ⟨m,A,_⟩ := hs.2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,hc,_⟩ := hs.2.2.2.2.1 _ (tendsto_add_atTop_nat m) A
  exact hc.1

variable {α : ℝ}

def LocalBound (η α : ℝ) (i : ℕ) (A : Lit σ P C B S T α i) (t : ℝ)
    (K : Packet J (Pt (S i).dim) p) :=
  K.Good A.val.val (field σ P C B S i) (onBit σ P C B S i) (distance r p J η) t

theorem packets_along (hs : Survey σ P C B S T η) (hα : 0 < α)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (A : ∀ n, Lit σ P C B S T α (f n))
    {t : ℝ} (ht : 0 < t) :
    ∃ n K, LocalBound σ P C B S T η α (f n) (A n) t K := by
  let U := fun n => (A n).val
  obtain ⟨ε,M,q,D,_,_,hb,hc,F,E,g,he,hv,hd,hg,hr,_⟩ := hs.2.2.2.2.1 f hf U
  let v : ∀ n, Cell T f U (n+q) ↪ Pt (S (f (n+q))).dim := fun _ =>
    Function.Embedding.subtype _
  let w := fun n => ⇑(v n)
  let K : ∀ n, Packet J (Pt (S (f (n+q))).dim) p := fun n =>
    ⟨(M (n+q)).A,inferInstance,inferInstance,D.chart E w g n,(M (n+q)).z⟩
  have hsg : ∀ᶠ n in atTop, 0 < (E n).size ∧ g n ≠ 0 := by
    filter_upwards [D.signal_gap E hv hd F g hg hr hc.1 hα] with n hn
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
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅⟩ := (hsg.and ((D.coverage E hv hd v).and
    ((hh.eventually_lt_const ht).and (hl.and ho)))).exists
  refine ⟨n+q,K n,(M (n+q)).square,h₁.1,(hv n).distance,(hv n).inv,(hv n).min,
    hg n,h₁.2,fun i => (D.view E n i).property,?_,h₃.le,h₄,h₅.le⟩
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

theorem packets_uniform (hs : Survey σ P C B S T η) (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in atTop, ∀ A : Lit σ P C B S T α i, ∃ K, LocalBound σ P C B S T η α i A t K :=
  cofinal_all _ (fun f hf A => packets_along σ P C B S T hs hα f hf A ht)

end LinearTest.Hon.FiniteImage
