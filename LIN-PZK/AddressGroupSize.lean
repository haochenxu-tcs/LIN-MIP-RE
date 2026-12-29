import AddressGroup
import AddressSize

/-! Lemma 2.11 with the parameters of equation (9). -/

namespace PZK.AddressGroup
open LinearTest.Draw PZK.Address

theorem card_E (m : ℕ) :
    Fintype.card (GroupAt (level m + 1)) = 168 * count m := by
  rw [card, count_eq]
  rfl

instance count_neZero (m : ℕ) : NeZero (count m) :=
  ⟨Nat.ne_of_gt ((by decide : 0 < 2).trans_le (count_bound m))⟩

noncomputable def φE (m : ℕ) (i : Fin (count m)) : GroupAt (level m + 1) :=
  φ (level m) (Fin.cast (count_eq m) i)

theorem φE_injective (m : ℕ) : Function.Injective (φE m) :=
  (φ_injective (level m)).comp (Fin.cast_injective (count_eq m))

@[simp] theorem φE_zero (m : ℕ) : φE m 0 = 1 := by
  change φ (level m) 0 = 1
  exact φ_zero _

theorem lemma_2_11 (m : ℕ) :
    Function.Surjective (reduction (level m + 1)) ∧
    Fintype.card (GroupAt (level m + 1)) = 168 * count m ∧
    Function.Injective (φE m) ∧ φE m 0 = 1 :=
  ⟨surjective _, card_E _, φE_injective _, φE_zero _⟩

end PZK.AddressGroup
