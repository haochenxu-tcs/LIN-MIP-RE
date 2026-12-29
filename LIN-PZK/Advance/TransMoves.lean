import Advance.TransNumbered
import Advance.TransBoundary

/-! # Cost of completing the equal-number partial matching
All estimates use normalized signal weights, including the mass
lost to size discrepancies. -/
noncomputable section
namespace LinearTest.Expand.Stage.Cut
open Equiv Decomp ExpanderMass Finset Regroup Pruning.Corners.ChamberSlots
open scoped Classical BigOperators

theorem avg_pred {T : Type} [Fintype T] (P : T → Prop) :
    (𝔼 z, LinearTest.Repair.ind (P z)) = density {z | P z} := avg_ind _

theorem prefix_loss {m k : ℕ} {δ : ℝ} (hm : 0 < m) (hl : k ≤ m)
    (hk : 1-δ < (k:ℝ)/m) (P : Fin m → Prop) (hp : ∀ x, x.val < k → P x) :
    density {x | ¬ P x} ≤ δ := by
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let e : Fin k ↪ Fin m := Fin.castLEEmb hl
  have he : {x | ¬ P x} ⊆ (Set.range e)ᶜ := by
    rintro _ hn ⟨x,rfl⟩
    exact hn (hp _ x.isLt)
  have hr : points (Set.range e) = univ.map e := by ext; simp [Set.mem_range]
  refine (mono he).trans ?_
  rw [density_compl,density,hr,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
  linarith only [hk]

variable {G I Ω R : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)
    (r : Cut.Signal s f α → R) (U : Perm Ω) (δ : ℝ)

def Preserves : Prop := ∀ A B : Cut.Signal s f α, s.Pair U δ A.val B.val → r A = r B

def Extends (π : ∀ j, Perm (Copies s f α r j)) : Prop :=
  ∀ j x y, numbered s f α r U δ j x y → π j x = y

variable (π : ∀ j, Perm (Copies s f α r j))

theorem shift_local (hπ : Extends s f α r U δ π) (h₀ : 0 ≤ δ)
    (hr : Preserves s f α r U δ) (A : Cut.Signal s f α) :
    density {x : Fin (Cut.signalSize s f α A) |
      ¬ numbered s f α r U δ (key r A) (copy r (Cut.signalSize s f α) A x)
        (π _ (copy r (Cut.signalSize s f α) A x))} ≤ δ + cellLoss s f α U δ A := by
  haveI : Nonempty (Fin (Cut.signalSize s f α A)) :=
    ⟨⟨0,Cut.signal_size_pos s f α A⟩⟩
  unfold cellLoss
  split
  next hm =>
    obtain ⟨B,hp⟩ := hm
    let k := Fintype.card (s.Domain U A.val B.val)
    have h₁ : k ≤ Cut.signalSize s f α A :=
      Fintype.card_le_of_injective _ (Subtype.val_injective)
    have h₂ : k ≤ Cut.signalSize s f α B := Fintype.card_le_of_injective _
      ((Function.Embedding.subtype _).injective.comp (s.transfer U A.val B.val).injective)
    rw [add_zero]
    refine prefix_loss (Cut.signal_size_pos s f α A) h₁ hp.sizes.1 _ ?_
    intro x hx
    let y : Copies s f α r (key r A) := ⟨⟨B,(hr A B hp).symm⟩,⟨x.val,hx.trans_le h₂⟩⟩
    have hy : numbered s f α r U δ (key r A) (copy r (Cut.signalSize s f α) A x) y :=
      ⟨hp,rfl⟩
    rw [hπ _ _ _ hy]
    exact hy
  next => exact le_add_of_nonneg_of_le h₀ (density_le_one _)

variable [DecidableEq R]

def moveCost := ∑ j, weight r (Cut.signalSize s f α) j *
  density {x | ¬ numbered s f α r U δ j x (π j x)}

theorem moveCost_bound (hπ : Extends s f α r U δ π) (hr : Preserves s f α r U δ)
    (ht : 1/288 ≤ Cut.signalTotal s f α) (ha : 0 < α) (hg : Gap s f α)
    (h₀ : 0 ≤ δ) (hd : δ ≤ 1/2) (hδ : δ ≤ α/4) :
    moveCost s f α r U δ π ≤ δ + 288 *
      (density (s.missed U δ) + (2/α) * density {x | f (U x) ≠ f x}) := by
  let F := fun j x => LinearTest.Repair.ind (¬ numbered s f α r U δ j x (π j x))
  have he : moveCost s f α r U δ π =
      ∑ j, weight r (Cut.signalSize s f α) j * (𝔼 x, F j x) := by
    simp only [moveCost,F,avg_pred]
  rw [he,Cut.signal_regroup_all]
  refine le_trans (b := ∑ A, Cut.signalWeight s f α A *
    (δ + cellLoss s f α U δ A)) ?_ ?_
  · apply sum_le_sum
    intro A _
    apply mul_le_mul_of_nonneg_left _ (Cut.signalWeight_nonneg s f α A)
    simp only [F,avg_pred]
    exact shift_local s f α r U δ π hπ h₀ hr A
  · simp only [mul_add (Cut.signalWeight s f α _),sum_add_distrib,← sum_mul,Cut.signalWeight_sum s f α ht,one_mul]
    exact add_le_add le_rfl (cellLoss_bound s f α U δ ht ha hg hd hδ)

theorem moves_bound (hr : Preserves s f α r U δ)
    (ht : 1/288 ≤ Cut.signalTotal s f α) (ha : 0 < α) (hg : Gap s f α)
    (h₀ : 0 ≤ δ) (hd : δ ≤ 1/2) (hδ : δ ≤ α/4) :
    moveCost s f α r U δ (fun j => moves s f α r U δ j) ≤ δ + 288 *
      (density (s.missed U δ) + (2/α) * density {x | f (U x) ≠ f x}) :=
  moveCost_bound s f α r U δ _ (fun j _ _ => moves_apply s f α r U δ j hd)
    hr ht ha hg h₀ hd hδ

end LinearTest.Expand.Stage.Cut
