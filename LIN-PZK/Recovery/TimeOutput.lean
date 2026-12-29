import Recovery.TimeGadgets

/-! # End-to-end semantics of the parity compiler from a bounded word

Inputs are the supplied tape-to-word map and the optional pin. The
correctness proof never assumes a running-time bound on that map. The
one-pass bound starts once its output and the random fields are available.
All uses of inverse encodings below occur in comparing strategies only.
-/
namespace LinearTest.Time.Encode
open Parity Names Game Finset
open scoped BigOperators

variable {L b m : ℕ} {A I : Type} [Fintype A] (φ : I ↪ Bus A m) (ψ : Bits m ≃ Bits m)
  (hm : 0 < m) (w : Bits m → List I) (hw : ∀ z, (w z).length ≤ L)
  (j : Option (Var I (Bits m) L))

def signals (x : Fields m b) :=
  Program.contents ((compiler A L b).execute m (data φ ψ w j hw x)).1

def aliceKey (hm : 0 < m) (x : Fields m b) : RowKey m b :=
  let u := signals φ ψ w hw j x ⟨0,hm⟩
  if u.1 then .inr u.2.1 else .inl (x.1,x.2.1)

def bobKey (x : Fields m b) (c : Digits 2) : Bus (Option (Var A Bool L)) m :=
  fun k =>
    let u := signals φ ψ w hw j x k
    u.2.2 (column u.1 c)

def check (hm : 0 < m) (x : Fields m b) (c : Digits 2) (a : Digits 4) (d : Bool) : Bool :=
  let u := signals φ ψ w hw j x ⟨0,hm⟩
  grade u.1 u.2.1 c a d

theorem signal_ok (x : Fields m b) (k : Fin m) :
    signals φ ψ w hw j x k = send (rename (symbol φ k) (symbol ψ.toEmbedding k))
      (out (printed (lists w L) j (ticket (lists w L) j x))) := by
  rw [signals,Program.execute_spec]
  exact (congrFun (Program.buffer_eq _) k).trans (compiler_ok φ ψ w hw j x k)

theorem alice_ok (x : Fields m b) : aliceKey φ ψ w hw j hm x = ticket (lists w L) j x := by
  simp only [aliceKey,signal_ok,send,out]
  rcases x with ⟨z,a,p,q⟩
  cases p
  · cases j <;> cases q <;> rfl
  · by_cases h : read a < ((lists w L) z).length <;>
      simp [ticket,h,printed,expandKey,display]

theorem bob_ok (x : Fields m b) (c : Digits 2) :
    bobKey φ ψ w hw j x c =
      bobName φ ψ.toEmbedding ((printed (lists w L) j (ticket (lists w L) j x)).bob c) := by
  funext k
  simp only [bobKey,signal_ok,send,out,Printed.bob,bobName]

theorem check_ok (x : Fields m b) (c : Digits 2) (a : Digits 4) (d : Bool) :
    check φ ψ w hw j hm x c a d =
      (printed (lists w L) j (ticket (lists w L) j x)).grade c a d := by
  simp only [check,signal_ok,send,out,Printed.grade]

omit [Fintype A] in
theorem good : RowGame.Good (lists w L) :=
  fun z => Names.emit_distinct L z (w z)

noncomputable section
variable [Fintype I]

abbrev parityGame (b L : ℕ) (w : Bits m → List I)
    (j : Option (Var I (Bits m) L)) :=
  RowGame.game b (lists w L) j (good w)

theorem alice_exact (x y : Fields m b) :
    aliceKey φ ψ w hw j hm x = aliceKey φ ψ w hw j hm y ↔
      (parityGame b L w j).draw (reindex m b x) =
        (parityGame b L w j).draw (reindex m b y) := by
  rw [alice_ok,alice_ok]
  exact ticket_exact _ _ _ _ _ _

omit [Fintype I] in
include hm in
theorem bob_exact (x y : Fields m b) (c d : Digits 2) :
    bobKey φ ψ w hw j x c = bobKey φ ψ w hw j y d ↔
      (printed (lists w L) j (ticket (lists w L) j x)).bob c =
      (printed (lists w L) j (ticket (lists w L) j y)).bob d := by
  rw [bob_ok,bob_ok,(bobName_exact φ ψ.toEmbedding hm).eq_iff]

/-- Pulling an arbitrary strategy back along the two name encodings. -/
def payoff (hm : 0 < m) (S : Strategy (parityGame b L w j)) (x : Fields m b) (c : Digits 2) : ℝ :=
  win S.state (S.alice (row (lists w L) j b (good w) (aliceKey φ ψ w hw j hm x)))
    (S.bob (RowGame.idx _ (Function.invFun (bobName φ ψ.toEmbedding) (bobKey φ ψ w hw j x c))))
    (fun a d => check φ ψ w hw j hm x c (pad a) d)

theorem output_score (S : Strategy (parityGame b L w j)) :
    (𝔼 x, 𝔼 c, payoff φ ψ w hw j hm S x c) = score S := by
  rw [← fields_score (lists w L) j b (good w)]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro c _
  simp only [payoff,bob_ok,Function.leftInverse_invFun (bobName_exact φ ψ.toEmbedding hm) _,
    check_ok,tested]
  rw [alice_ok]

end
end LinearTest.Time.Encode


