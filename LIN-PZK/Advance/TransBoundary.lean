import Advance.TransCutRank
import Advance.ControlMass
import Advance.LineSignalPair
/-! # Conditioning the partial matching on positive signal
Unmatched signal cells are charged to missed vertices and to
disagreements between the original colors. -/
noncomputable section
namespace LinearTest.Expand.Stage.Cut
open Equiv ExpanderMass Decomp Finset
open scoped Classical BigOperators
variable {G I Ω : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)

def localMass (P : Set Ω) (A : s.Cell) : ℝ := density {x : s.Space A | x.val ∈ P}

theorem localMass_bound (ht : 1/288 ≤ Cut.signalTotal s f α) (P : Set Ω) :
    (∑ A : Cut.Signal s f α, Cut.signalWeight s f α A * localMass s P A.val) ≤
      288 * density P := by
  let g (A : s.Cell) := localMass s P A * density A.val
  let Q (A : s.Cell) := α ≤ density {x : s.Space A | f x.val ≠ 0}
  have he : (∑ A : s.Cell, g A) = density (P ∩ (missing s.K)ᶜ) := by
    rw [s.disintegrate,sum_subtype s.K (fun _ => Iff.rfl)]
    rfl
  have hu : (∑ A : Cut.Signal s f α, g A.val) ≤ density P := by
    refine le_trans ?_ (mono (Set.inter_subset_left (s := P) (t := (missing s.K)ᶜ)))
    rw [← he,← Fintype.sum_subtype_add_sum_subtype Q]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      mul_nonneg (density_nonneg _) (density_nonneg _))
  have hp : 0 < Cut.signalTotal s f α := lt_of_lt_of_le (by norm_num) ht
  have hh (A : Cut.Signal s f α) : Cut.signalWeight s f α A * localMass s P A.val =
      g A.val / Cut.signalTotal s f α := by
    rw [Cut.signalWeight,div_mul_eq_mul_div,mul_comm]
  simp only [hh,← sum_div]
  apply (div_le_iff₀ hp).mpr
  refine hu.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left ht (density_nonneg P)]

def Gap : Prop := ∀ A : s.Cell, density {x : s.Space A | f x.val ≠ 0} ≤ α/2 ∨
    2*α ≤ density {x : s.Space A | f x.val ≠ 0}

variable (U : Perm Ω) (δ : ℝ)

def cellLoss (A : Cut.Signal s f α) : ℝ :=
  if ∃ B : Cut.Signal s f α, s.Pair U δ A.val B.val then 0 else 1

theorem cellLoss_nonneg (A : Cut.Signal s f α) : 0 ≤ cellLoss s f α U δ A := by
  unfold cellLoss
  split <;> norm_num

theorem transfer (ha : 0 < α) (hg : Gap s f α) (hd : δ ≤ 1/2) (hδ : δ ≤ α/4)
    (A : Cut.Signal s f α) (B : s.Cell) (hp : s.Pair U δ A.val B)
    (he : localMass s {x | f (U x) ≠ f x} A.val ≤ α/2) :
    α ≤ density {x : s.Space B | f x.val ≠ 0} := by
  have h₁ := (hg A.val).resolve_left fun hn => by linarith only [hn,A.property,ha]
  have h₂ := (abs_le.mp (hp.signal_difference hd f)).2
  change density {x : s.Space A.val | f (U x.val) ≠ f x.val} ≤ α/2 at he
  linarith only [h₁,h₂,hδ,he]

theorem cellLoss_local (ha : 0 < α) (hg : Gap s f α) (hd : δ ≤ 1/2) (hδ : δ ≤ α/4)
    (A : Cut.Signal s f α) : cellLoss s f α U δ A ≤
      localMass s (s.missed U δ) A.val + (2/α) * localMass s {x | f (U x) ≠ f x} A.val := by
  have hn : 0 ≤ localMass s (s.missed U δ) A.val := density_nonneg _
  have hm : 0 ≤ (2/α) * localMass s {x | f (U x) ≠ f x} A.val :=
    mul_nonneg (by positivity) (density_nonneg _)
  unfold cellLoss
  split
  · exact add_nonneg hn hm
  next hbad =>
    by_cases he : localMass s {x | f (U x) ≠ f x} A.val ≤ α/2
    · have ht : {x : s.Space A.val | x.val ∈ s.missed U δ} = Set.univ := by
        apply Set.eq_univ_of_forall
        rintro x ⟨C,B,hC,_,hp⟩
        obtain rfl := s.same_cell x.property hC
        exact hbad ⟨⟨B,Cut.transfer s f α U δ ha hg hd hδ A B hp he⟩,hp⟩
      refine le_add_of_le_of_nonneg ?_ hm
      rw [localMass,ht,density]
      rw [show points (Set.univ : Set (s.Space A.val)) = univ by ext; simp,card_univ,
        div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    · apply le_add_of_nonneg_of_le hn
      rw [div_mul_eq_mul_div,le_div_iff₀ ha]
      linarith only [he]

theorem cellLoss_bound (ht : 1/288 ≤ Cut.signalTotal s f α)
    (ha : 0 < α) (hg : Gap s f α) (hd : δ ≤ 1/2) (hδ : δ ≤ α/4) :
    (∑ A : Cut.Signal s f α, Cut.signalWeight s f α A * cellLoss s f α U δ A) ≤
      288 * (density (s.missed U δ) + (2/α) * density {x | f (U x) ≠ f x}) := by
  refine (sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
    (cellLoss_local s f α U δ ha hg hd hδ A) (Cut.signalWeight_nonneg s f α A)).trans ?_
  simp only [mul_add,sum_add_distrib,mul_left_comm (Cut.signalWeight _ _ _ _) (2/α),
    mul_left_comm (288:ℝ) (2/α),← mul_sum]
  exact add_le_add (localMass_bound s f α ht _) (mul_le_mul_of_nonneg_left
    (localMass_bound s f α ht _) (by positivity))

end LinearTest.Expand.Stage.Cut
