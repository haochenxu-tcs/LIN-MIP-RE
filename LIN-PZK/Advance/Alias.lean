import Advance.AliasDraw

/-! # Relabeling questions preserves every attainable score
Unasked questions are completed by deterministic POVMs in the original
local dimensions. No purification, dilation, or maximization is used. -/
noncomputable section
namespace LinearTest.Game.SameDraw
open Matrix Finset
open scoped Classical BigOperators Matrix ComplexOrder
set_option maxHeartbeats 180000

private def fixedEffect {D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
    (x : X) : POVM D X where
  effect y := if y = x then 1 else 0
  positive y := by
    split
    · exact PosSemidef.one
    · exact PosSemidef.zero
  complete := by simp

abbrev Measurement (m n : ℕ) := POVM (Fin m) (Fin n → Bool)

def recast {m a b : ℕ} (h : a = b) (A : Measurement m a) : Measurement m b :=
  h ▸ A

private theorem recast_congr {R : Type} {m : ℕ} {n : R → ℕ}
    (A : ∀ r, Measurement m (n r)) {r s : R} {k : ℕ}
    (hr : n r = k) (hs : n s = k) (h : r = s) :
    recast hr (A r) = recast hs (A s) := by subst s; rfl

variable {G H : LCS} {J K : Type} (d : SameDraw G H J K) (S : Strategy G)

def transferAlice (r : Fin H.rows) : Measurement S.aliceDim (H.arity r) :=
  if h : ∃ t, H.draw (d.e t).1 = r then
    recast ((d.arity h.choose).trans (congrArg H.arity h.choose_spec)) (S.alice (G.draw h.choose.1))
  else fixedEffect (fun _ => false)

theorem transferAlice_draw (t : (Fin G.tape → Bool) × J) :
    d.transferAlice S (H.draw (d.e t).1) = recast (d.arity t) (S.alice (G.draw t.1)) := by
  have h : ∃ u, H.draw (d.e u).1 = H.draw (d.e t).1 := ⟨t,rfl⟩
  rw [transferAlice,dif_pos h]
  exact recast_congr (n:=G.arity) S.alice _ _ ((d.alias _ _).mpr h.choose_spec)

abbrev Incidences (G : LCS) (J : Type) :=
  Σ t : (Fin G.tape → Bool) × J, Fin (G.arity (G.draw t.1))

def target (z : Incidences G J) :=
  H.port (H.draw (d.e z.1).1) (Fin.cast (d.arity z.1) z.2)

def transferBob (v : Fin H.vars) : POVM (Fin S.bobDim) Bool :=
  if h : ∃ z, d.target z = v then S.bob (G.port (G.draw h.choose.1.1) h.choose.2)
  else fixedEffect false

theorem transferBob_draw (t : (Fin G.tape → Bool) × J) (i : Fin (G.arity (G.draw t.1))) :
    d.transferBob S (H.port (H.draw (d.e t).1) (Fin.cast (d.arity t) i)) =
      S.bob (G.port (G.draw t.1) i) := by
  have h : ∃ z, d.target z = H.port (H.draw (d.e t).1) (Fin.cast (d.arity t) i) :=
    ⟨⟨t,i⟩,rfl⟩
  rw [transferBob,dif_pos h]
  exact congrArg S.bob ((d.port h.choose.1 t h.choose.2 i).mpr h.choose_spec)

def transfer : Strategy H where
  aliceDim := S.aliceDim
  bobDim := S.bobDim
  alicePos := S.alicePos
  bobPos := S.bobPos
  state := S.state
  alice := d.transferAlice S
  bob := d.transferBob S

private def evaluate {m n k : ℕ} (ρ : State (Fin m × Fin n))
    (A : Measurement m k) (B : Fin k → POVM (Fin n) Bool) (r : Bool) :=
  𝔼 i, win ρ A (B i) (fun x b => (parity x == r) && (x i == b))

private theorem evaluate_recast {m n k l : ℕ} (ρ : State (Fin m × Fin n))
    (A : Measurement m k) (B : Fin k → POVM (Fin n) Bool)
    (C : Fin l → POVM (Fin n) Bool) {r s : Bool}
    (h : k = l) (hB : ∀ i, C (Fin.cast h i) = B i) (hr : r = s) :
    evaluate ρ A B r = evaluate ρ (recast h A) C s := by
  subst l s
  have he : C = B := funext hB
  subst C
  rfl

theorem rowWin_transfer (t : (Fin G.tape → Bool) × J) :
    rowWin (d.transfer S) (H.draw (d.e t).1) = rowWin S (G.draw t.1) := by
  change evaluate S.state (d.transferAlice S (H.draw (d.e t).1))
    (fun i => d.transferBob S (H.port (H.draw (d.e t).1) i)) (H.rhs (H.draw (d.e t).1)) =
    evaluate S.state (S.alice (G.draw t.1))
      (fun i => S.bob (G.port (G.draw t.1) i)) (G.rhs (G.draw t.1))
  rw [transferAlice_draw]
  exact (evaluate_recast S.state _ _ _ (d.arity t) (d.transferBob_draw S t) (d.rhs t)).symm

theorem score_extra (S : Strategy G) (J : Type) [Fintype J] [Nonempty J] :
    score S = 𝔼 t : (Fin G.tape → Bool) × J, rowWin S (G.draw t.1) := by
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const,score]

variable [Fintype J] [Nonempty J] [Fintype K] [Nonempty K]

theorem score_transfer : score (d.transfer S) = score S := by
  rw [score_extra (d.transfer S) K,score_extra S J]
  exact (Fintype.expect_equiv d.e _ _ fun t => (d.rowWin_transfer S t).symm).symm

include d

theorem ranges : Set.range (score (G:=G)) = Set.range (score (G:=H)) := by
  ext r
  constructor
  · rintro ⟨T,rfl⟩
    exact ⟨d.transfer T,d.score_transfer T⟩
  · rintro ⟨T,rfl⟩
    exact ⟨d.symm.transfer T,d.symm.score_transfer T⟩

theorem attained : Game.attained G ↔ Game.attained H := by
  change (1:ℝ) ∈ Set.range (score (G:=G)) ↔ (1:ℝ) ∈ Set.range (score (G:=H))
  rw [d.ranges]

theorem value : Game.value G = Game.value H := congrArg sSup d.ranges

end LinearTest.Game.SameDraw
