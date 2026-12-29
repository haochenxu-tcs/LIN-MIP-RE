import BlockNames

/-!
# Discarding zero-probability rows (Definition 2.4)

The reference library tests `ArityFour` on every indexed row, whereas
the manuscript ignores zero-probability rows. The renumbering here keeps
one name for each reachable row, including names specifying duplicate
equations. Both directions preserve every strategy score exactly.
-/

noncomputable section
namespace PZK.Trim
open LinearTest.Game PZK.Blocks Finset
open scoped Classical BigOperators ComplexOrder

variable (G : LCS)

/-- The manuscript's arity bound, only at positive-probability rows. -/
def ActiveFour : Prop := ∀ r, r ∈ Set.range G.draw → G.arity r ≤ 4

def code : Support G ≃ Fin (Fintype.card (Support G)) := Fintype.equivFin _

def row (q : Fin (Fintype.card (Support G))) : Fin G.rows := ((code G).symm q).val

@[simp] theorem row_code (r : Support G) : row G (code G r) = r.val := by
  simp [row]

def game : LCS where
  tape := G.tape
  rows := Fintype.card (Support G)
  vars := G.vars
  draw t := code G (base G t)
  arity q := G.arity (row G q)
  positive q := G.positive (row G q)
  maxArity := G.maxArity
  width q := G.width (row G q)
  port q := G.port (row G q)
  distinct q := G.distinct (row G q)
  rhs q := G.rhs (row G q)

theorem surj : Function.Surjective (game G).draw :=
  (code G).surjective.comp (base_surj G)

theorem support_card : Fintype.card (Support (game G)) = Fintype.card (Support G) := by
  let e : Support (game G) ≃ Fin (game G).rows :=
    ⟨Subtype.val, fun q => ⟨q,surj G q⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem arity (h : ActiveFour G) : ArityFour (game G) :=
  fun q => h _ ((code G).symm q).property

theorem active_iff : ActiveFour G ↔ ArityFour (game G) := by
  refine ⟨arity G,fun h r hr => ?_⟩
  have he : G.arity (row G (code G ⟨r,hr⟩)) ≤ 4 := h _
  rwa [row_code] at he

theorem of_arity (h : ArityFour G) : ActiveFour G := fun r _ => h r

def restrict (S : Strategy G) : Strategy (game G) where
  aliceDim := S.aliceDim
  bobDim := S.bobDim
  alicePos := S.alicePos
  bobPos := S.bobPos
  state := S.state
  alice q := S.alice (row G q)
  bob := S.bob

theorem restrict_row (S : Strategy G) (r : Support G) :
    rowWin (restrict G S) (code G r) = rowWin S r.val :=
  congrArg (rowWin S) (row_code G r)

theorem restrict_score (S : Strategy G) : score (restrict G S) = score S :=
  expect_congr rfl fun t _ => restrict_row G S (base G t)

private def dummy (d : ℕ) (r : Fin G.rows) : POVM (Fin d) (Answer G r) where
  effect a := if a = (fun _ => false) then 1 else 0
  positive a := by
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  complete := by simp

/-- Give arbitrary legal measurements on rows that can never be asked. -/
def extend (T : Strategy (game G)) : Strategy G where
  aliceDim := T.aliceDim
  bobDim := T.bobDim
  alicePos := T.alicePos
  bobPos := T.bobPos
  state := T.state
  alice r := if h : r ∈ Set.range G.draw then
    Eq.mp (congrArg (fun s => POVM (Fin T.aliceDim) (Answer G s))
      (row_code G ⟨r,h⟩)) (T.alice (code G ⟨r,h⟩))
    else dummy G T.aliceDim r
  bob := T.bob

theorem extend_row (T : Strategy (game G)) (r : Support G) :
    rowWin T (code G r) = rowWin (extend G T) r.val := by
  let W (s : Fin G.rows) (A : POVM (Fin T.aliceDim) (Answer G s)) :=
    𝔼 i, win T.state A (T.bob (G.port s i)) (accepts (G := G) s i)
  have ht {s t : Fin G.rows} (e : s = t) (A : POVM (Fin T.aliceDim) (Answer G s)) :
      W s A = W t (Eq.mp (congrArg (fun q => POVM (Fin T.aliceDim) (Answer G q)) e) A) := by
    subst t
    rfl
  change W (row G (code G r)) (T.alice (code G r)) = W r.val ((extend G T).alice r.val)
  simp only [extend, dif_pos r.property]
  exact ht (row_code G r) (T.alice (code G r))

theorem extend_score (T : Strategy (game G)) : score T = score (extend G T) :=
  expect_congr rfl fun t _ => extend_row G T (base G t)

theorem ranges : Set.range (score (G := game G)) = Set.range (score (G := G)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨T,rfl⟩
    exact ⟨extend G T,(extend_score G T).symm⟩
  · rintro _ ⟨S,rfl⟩
    exact ⟨restrict G S,restrict_score G S⟩

theorem perfect : attained (game G) ↔ attained G := by
  change (1 : ℝ) ∈ Set.range (score (G := game G)) ↔ (1 : ℝ) ∈ Set.range (score (G := G))
  rw [ranges]

theorem value_eq : value (game G) = value G := congrArg sSup (ranges G)

end PZK.Trim
