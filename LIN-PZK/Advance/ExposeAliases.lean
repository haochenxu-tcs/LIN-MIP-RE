import Advance.ClockRows

/-! # Port incidences in two possibly different sampled rows

A valid incidence index is read back unchanged. The same injective
encoding of optional parity variables is used on all rows, including the
padding variable and both singleton branches. -/
noncomputable section
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 360000
namespace LinearTest.Time.Clock
open Parity Encode Names
open scoped Classical

abbrev four (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

theorem incident_four {n : ℕ} (h : n = 1 ∨ n = 4) (u : Fin n) :
    incident h (two (four u.val)) = u := by
  rcases h with rfl | rfl
  · exact Subsingleton.elim _ _
  apply Fin.ext
  change (column false (two (four u.val))).val = u.val
  rw [column_two]
  exact Nat.mod_eq_of_lt u.isLt

theorem arity_of_decide {n : ℕ} (h : n = 1 ∨ n = 4) :
    (if decide (n = 1) then 1 else 4) = n := by
  rcases h with rfl | rfl <;> decide

section
variable {t b : ℕ} {V : Type} [Fintype V] (l : Bits t → List (Triple V))
    (j : Option V) (good : RowGame.Good l)

theorem printed_lookup (x : Fields t b) :
    let G := RowGame.game b l j good
    ∀ u : Fin (G.arity (G.draw (reindex t b x))),
      RowGame.idx V ((printed l j (ticket l j x)).bob (two (four u.val))) =
        G.port (G.draw (reindex t b x)) u := by
  dsimp only
  rw [fields_draw]
  obtain ⟨h,_,_,hp⟩ := printed_ok l j b good (ticket l j x)
  intro u
  rw [hp,incident_four]

theorem printed_shape (x : Fields t b) :
    let G := RowGame.game b l j good
    let r := printed l j (ticket l j x)
    (if r.single then 1 else 4) = G.arity (G.draw (reindex t b x)) ∧
      r.rhs = G.rhs (G.draw (reindex t b x)) := by
  dsimp only
  rw [fields_draw]
  obtain ⟨h,hs,hr,_⟩ := printed_ok l j b good (ticket l j x)
  exact ⟨by rw [hs]; exact arity_of_decide h,hr⟩
end

variable {t m b L : ℕ} {I T A : Type} [Fintype I]
    (φ : I ↪ Bus A m) (ψ : Bits t ↪ Bus T m)
    (w : Bits t → List I) (j : Option (Var I (Bits t) L))

theorem expose_shape (x : Fields t b) :
    let G := parityGame b L w j
    let r := expose φ ψ w j (ticket (lists w L) j x)
    (if r.2.1 then 1 else 4) = G.arity (G.draw (reindex t b x)) ∧
      r.2.2.1 = G.rhs (G.draw (reindex t b x)) :=
  printed_shape (lists w L) j (good w) x

theorem expose_cross (hm : 0 < m) (x y : Fields t b) :
    let G := parityGame b L w j
    let r := expose φ ψ w j (ticket (lists w L) j x)
    let s := expose φ ψ w j (ticket (lists w L) j y)
    ∀ (u : Fin (G.arity (G.draw (reindex t b x))))
      (v : Fin (G.arity (G.draw (reindex t b y)))),
      r.2.2.2 (four u.val) = s.2.2.2 (four v.val) ↔
        G.port (G.draw (reindex t b x)) u = G.port (G.draw (reindex t b y)) v := by
  intro G r s u v
  dsimp only [r,s,expose]
  rw [(bobName_exact φ ψ hm).eq_iff,← (RowGame.idx _).injective.eq_iff,
    printed_lookup (lists w L) j (good w) x u,printed_lookup (lists w L) j (good w) y v]

end LinearTest.Time.Clock
