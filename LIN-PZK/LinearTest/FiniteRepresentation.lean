import LinearTest.SignedUnitary
import LinearTest.ReflectGroup

/-!
# A finite faithful unitary representation with reflection factors

The same finite group and the same representation contain a factorization
for each element of the supplied finite group. The designated central
involution acts by the prescribed scalar on the entire space.
-/
noncomputable section
namespace LinearTest.ReflectGroup
open Matrix

variable {G : Type} [Finite G] [Group G] (j : G)
    (hne : j ≠ 1) (hj : j * j = 1) (hc : ∀ g, g * j = j * g)

include hne hj hc

theorem represent_faithfully :
    ∃ (F : Type) (_ : Group F) (_ : Fintype F) (ρ : G →* F)
      (d : ℕ) (_ : 0 < d) (π : F →* unitaryGroup (Fin d) ℂ),
      Function.Injective ρ ∧ Function.Injective π ∧ π (ρ j) = -1 ∧
      ∀ g, ∃ a b : F, a*a = 1 ∧ b*b = 1 ∧ a*b = ρ g := by
  obtain ⟨P,ρ,hρ,hpin,hN,hI,hF,hg⟩ := extend j hne hj hc
  obtain ⟨d,hd,π,hπ,hj'⟩ := P.faithful_model
  refine ⟨P.Central, inferInstance, Fintype.ofFinite _, ρ, d, hd, π, hρ, hπ, ?_, fun g => ?_⟩
  · rw [hpin, hj']
  · obtain ⟨a,b,ha,hb,h⟩ := hg g
    exact ⟨a,b,ha,hb,h.symm⟩

theorem represent :
    ∃ (F : Type) (_ : Group F) (_ : Fintype F) (ρ : G →* F)
      (d : ℕ) (_ : 0 < d) (π : F →* unitaryGroup (Fin d) ℂ),
      π (ρ j) = -1 ∧ ∀ g, ∃ a b : F, a*a = 1 ∧ b*b = 1 ∧ a*b = ρ g := by
  obtain ⟨F,hG,hF,ρ,d,hd,π,_,_,hpin,hg⟩ := represent_faithfully j hne hj hc
  exact ⟨F,hG,hF,ρ,d,hd,π,hpin,hg⟩

end LinearTest.ReflectGroup
