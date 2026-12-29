import Advance.ClockPOVM

/-! Exact score preservation in both directions. No assumptions on the
untrusted physical answers or on the dimensions, state or measurements. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
namespace LinearTest.Time.Clock
open Game Names Parity Encode Finset
open scoped Classical BigOperators

variable {T A I : Type} [Fintype I] {m t b L : ℕ} (hm : 0 < m)
    (φ : I ↪ Bus A m) (ψ : Bits t ↪ Bus T m) (w : Bits t → List I)
    (j : Option (Var I (Bits t) L))

def restrict (P : Physical T (Var A T L) m b) : Strategy (parityGame b L w j) where
  aliceDim := P.leftDim
  bobDim := P.rightDim
  alicePos := P.leftPos
  bobPos := P.rightPos
  state := P.state
  alice r := push (P.first (alice ψ (compressKey (lists w L) b ((RowGame.θ _).symm r))))
    (takeAnswer ((parityGame b L w j).arity r))
  bob i := P.second (bobName φ ψ ((RowGame.idx _).symm i))

def extend (S : Strategy (parityGame b L w j)) : Physical T (Var A T L) m b where
  leftDim := S.aliceDim
  rightDim := S.bobDim
  leftPos := S.alicePos
  rightPos := S.bobPos
  state := S.state
  first k := push (S.alice (row (lists w L) j b (good w) (Function.invFun (alice ψ) k))) pad
  second q := S.bob (RowGame.idx _ (Function.invFun (bobName φ ψ) q))

theorem restrict_round (P : Physical T (Var A T L) m b) (x : Fields t b) (c : Digits 2) :
    round hm P (broadcast φ ψ w j x c) =
      tested (lists w L) j b (good w) (restrict φ ψ w j P) x c := by
  obtain ⟨h,hs,_,_⟩ := printed_ok (lists w L) j b (good w) (ticket (lists w L) j x)
  simp only [round,broadcast,tested,restrict,push_win,Printed.grade,accepts]
  simp only [row,Equiv.symm_apply_apply,key_roundtrip] at *
  simp only [hs]
  congr 1
  funext a d
  congr 1
  exact (pad_take h a).symm

theorem extend_round (S : Strategy (parityGame b L w j)) (x : Fields t b) (c : Digits 2) :
    round hm (extend φ ψ w j S) (broadcast φ ψ w j x c) =
      tested (lists w L) j b (good w) S x c := by
  obtain ⟨h,hs,_,_⟩ := printed_ok (lists w L) j b (good w) (ticket (lists w L) j x)
  have he : Function.invFun (alice ψ) (fun i => alice ψ (ticket (lists w L) j x) i) =
      ticket (lists w L) j x := Function.leftInverse_invFun (alice_injective hm ψ) _
  simp only [round,broadcast,tested,extend,push_win,Printed.grade,accepts,
    Function.leftInverse_invFun (bobName_exact φ ψ hm) _,hs,mask_pad h]
  rw [he]
  congr 1
  funext a d
  congr 1
  exact mask_pad h a

theorem equivalent :
    Set.range (fun P : Physical T (Var A T L) m b =>
      𝔼 x : Fields t b, 𝔼 c, round hm P (broadcast φ ψ w j x c)) =
      Set.range (score (G:=parityGame b L w j)) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨P,rfl⟩
    refine ⟨restrict φ ψ w j P,?_⟩
    simp only [restrict_round,fields_score]
  · rintro ⟨S,rfl⟩
    refine ⟨extend φ ψ w j S,?_⟩
    simp only [extend_round,fields_score]

end LinearTest.Time.Clock
