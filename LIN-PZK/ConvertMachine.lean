import ConvertBudget

/-!
# Combining the deterministic prepass, selection and conversion clocks

The selector and the deterministic pass share the same underlying
sampler. Every sampled parity record has the advertised local name
and the four advertised port names.
-/

noncomputable section
namespace PZK.Input.Index.Block
open LinearTest LinearTest.Parity Transducer Nat.Partrec
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

variable {H : Type} [Fintype H] {p L s : ℕ} [Fact p.Prime] (D : Block H p L s)
  (pick : ∀ u, Bits (D.compressed u) → Test (IndexedTape.Letter Key (Group u) H) × ℕ)
  (h : ∀ u z, (pick u z).1 = TestResample.compact (D.tests u) z)

theorem produced (u : Instance) (x : Bits (D.bits u)) :
    (D.output u (pick u) (h u) x).1 = D.records u x :=
  by rw [D.output_eq]

theorem machine_cost (pre : Instance → ℕ) (c : Code)
    (hc : ∃ a d : ℕ, ∀ x z, pre (instanceOfCode c x) +
      (pick (instanceOfCode c x) z).2 ≤ a * (x.length+1)^d) :
    ∃ a d : ℕ, ∀ x z, pre (instanceOfCode c x) +
      (D.output (instanceOfCode c x) (pick (instanceOfCode c x))
        (h (instanceOfCode c x)) z).2 ≤ a * (x.length+1)^d := by
  obtain ⟨a,d,hc⟩ := hc
  have h₁ : Binary.Bounded (fun x => a * (x.length+1)^d) := ⟨a,d,fun _ => le_rfl⟩
  obtain ⟨e,f,hf⟩ := h₁.add (D.conversion_bounded c)
  refine ⟨e,f,fun x z => ?_⟩
  rw [D.output_eq]
  dsimp only
  rw [← Nat.add_assoc]
  exact (Nat.add_le_add (hc x _) le_rfl).trans (hf x)

end PZK.Input.Index.Block
