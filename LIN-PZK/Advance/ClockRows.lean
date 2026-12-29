import Advance.ClockOracle

/-! The row interface preserves both aliases and distinctness. Alice's
key determines the whole row, including its ordered list of Bob names.
Singleton rows report the same port at all four settings. -/
noncomputable section
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 1500000
namespace LinearTest.Time.Clock
open Parity Encode Names

variable {t k m b L : ℕ} {I T A V : Type}

abbrev Snapshot (T V : Type) (m b : ℕ) :=
  Bus (AKey T b) m × Bool × Bool × (Fin 4 → Bus (Option V) m)

def gather (hm : 0 < m) (y : Fin 4 → Bus (Msg T V b) m) : Snapshot T V m b :=
  let u := (y 0 ⟨0,hm⟩).2.2
  ((fun i => (y 0 i).1),u.1,u.2.1,fun j i => (y j i).2.1)

variable (φ : I ↪ Bus A m) (ψ : Bits t ↪ Bus T m) (w : Bits t → List I)
    (j : Option (Var I (Bits t) L))

def expose (r : RowKey t b) : Snapshot T (Var A T L) m b :=
  let row := printed (lists w L) j r
  (alice ψ r,row.single,row.rhs,fun i => bobName φ ψ (row.bob (two i)))

theorem gather_ok (hm : 0 < m) (x : Fields t b) :
    gather hm (fun i => broadcast φ ψ w j x (two i)) =
      expose φ ψ w j (ticket (lists w L) j x) := rfl

theorem expose_congr (hm : 0 < m) (x y : RowKey t b) :
    (expose φ ψ w j x).1 = (expose φ ψ w j y).1 ↔
    expose φ ψ w j x = expose φ ψ w j y :=
  ⟨fun h => congrArg (expose φ ψ w j) (alice_injective (b:=b) hm ψ h),
    fun h => congrArg Prod.fst h⟩

variable [Fintype I]

theorem expose_row (hm : 0 < m) (x y : Fields t b) :
    (expose φ ψ w j (ticket (lists w L) j x)).1 =
      (expose φ ψ w j (ticket (lists w L) j y)).1 ↔
      (parityGame b L w j).draw (reindex t b x) =
        (parityGame b L w j).draw (reindex t b y) :=
  (alice_injective (b:=b) hm ψ).eq_iff.trans (ticket_exact _ _ _ _ _ _)

theorem expose_ports (hm : 0 < m) (r : RowKey t b) (i h : Fin 4) :
    let q := expose φ ψ w j r
    q.2.2.2 i = q.2.2.2 h ↔ q.2.1 = true ∨ i = h := by
  let l := lists w L
  let G := parityGame b L w j
  let s := row l j b (good w) r
  obtain ⟨hu,hs,_,hp⟩ := printed_ok l j b (good w) r
  change bobName φ ψ ((printed l j r).bob (two i)) = bobName φ ψ ((printed l j r).bob (two h)) ↔
    (printed l j r).single = true ∨ i = h
  rw [(bobName_exact φ ψ hm).eq_iff,← (RowGame.idx _).injective.eq_iff,hp,hp,
    (G.distinct s).eq_iff,hs]
  have e : incident hu (two i) = incident hu (two h) ↔
      column (decide (G.arity s = 1)) (two i) = column (decide (G.arity s = 1)) (two h) :=
    ⟨fun h => Fin.ext (congrArg (@Fin.val (G.arity s)) h),fun h => Fin.ext (congrArg (@Fin.val 4) h)⟩
  rw [e]
  by_cases h1 : G.arity s = 1
  · change _ ↔ decide (G.arity s = 1) = true ∨ i = h
    simp [h1,column]
  · have h0 : decide (G.arity s = 1) = false := by simp [h1]
    change _ ↔ decide (G.arity s = 1) = true ∨ i = h
    rw [h0,column_two,column_two]
    simp

end LinearTest.Time.Clock
