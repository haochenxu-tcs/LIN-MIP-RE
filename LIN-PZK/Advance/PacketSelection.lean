import Advance.PacketAligned
import Advance.PacketEst
import Advance.LineSignalUniform
import Advance.TransBoundary
/-! A stable cut below the positive distance of the code, all ranks,
and a uniform approximation schedule on the original points. -/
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
    {ℓ : ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R atTop S d)
    (hc : phiC r p J ⊆ C) {δ : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)
    (hT : Survey σ P C B S T η)

open Expand.Stage

def cutoff (c : ℝ) : ℝ := min (1/72) (c/4)

theorem cutoff_pos {c : ℝ} (h : 0 < c) : 0 < cutoff c :=
  lt_min (by norm_num) (by positivity)

abbrev Collection (η : ℝ) (i : ℕ) (t : ℝ) :=
  Bundle (S i) (T.S i) (onBit σ P C B S i)
    (cutoff (distance r p J η)) (distance r p J η) t

def Attached {i : ℕ} {t : ℝ} (D : Collection σ P C B S T η i t) :=
  Cut.Gap (T.S i) (field σ P C B S i) (cutoff (distance r p J η)) ∧
    ∀ A, Aligned σ P C B S T hG i A.val t (D.K A)

include hs hc hp hT in
theorem collections {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in atTop, ∃ D : Collection σ P C B S T η i t, Attached σ P C B S T hG D := by
  let c := distance r p J η
  let a := cutoff c
  have hc' : 0 < c := survey_distance σ P C B S T hT
  have ha := cutoff_pos hc'
  have hi := aligned_uniform σ P C B S T hG hs hc hp hT ha ht
  have hg := signal_uniform σ P C B S T hT hc' (half_pos ha)
  filter_upwards [hi,hg,T.cover.eventually_lt_const (by norm_num : (0:ℝ) < 1/288),
      hs.signal (1/48) (by norm_num)] with i hi' hg' hm hf
  haveI : Nonempty (Pt (S i).dim) := by
    apply Fintype.card_pos_iff.mp
    have h' := hs.positive i
    unfold N at h'
    exact_mod_cast h'
  have htotal := Cut.signal_total (T.S i) (field σ P C B S i) a (min_le_left _ _) hm.le hf
  choose K hk hK using hi'
  refine ⟨⟨htotal,K,hk⟩,fun A => ?_,hK⟩
  refine (hg' A).imp (fun h => h.le) (fun h => le_trans ?_ h)
  have h' : cutoff c ≤ c / 4 := min_le_right .. 
  change 2 * cutoff c ≤ c / 2
  linarith

theorem choose_later {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ i in atTop, P n i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P n (φ n) := by
  choose k hk using fun n => eventually_atTop.mp (h n)
  let f : ℕ → ℕ := Nat.rec (k 0) (fun n v => max (v+1) (k (n+1)))
  refine ⟨f,strictMono_nat_of_lt_succ (fun n => lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_left (f n + 1) (k (n+1)))), fun n => hk n _ ?_⟩
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

def rate (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem rate_limit : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

include hs hc hp hT in
theorem choose_collection :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ D : ∀ n, Collection σ P C B S T η (φ n) (rate n),
        ∀ n, Attached σ P C B S T hG (D n) := by
  obtain ⟨φ,hφ,hh⟩ := choose_later (fun n =>
    collections σ P C B S T hG hs hc hp hT (show 0 < rate n by unfold rate; positivity))
  choose D hD using hh
  exact ⟨φ,hφ,D,hD⟩

end LinearTest.Hon.FiniteImage
