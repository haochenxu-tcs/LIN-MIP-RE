import Advance.ClockMessage
import Advance.ClockBuild

/-! The complete local conversion from test columns to prover questions. -/
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000
namespace LinearTest.Time.Clock
open Parity Names Encode

variable {m t k n L b : ℕ} {I A T O : Type} (p : ℕ) [Fact p.Prime]

abbrev VarSym (A T : Type) (p n L : ℕ) :=
  Var (Ref A p) T (cap p n L)

def convert (q : T) (r : Bool) (u : Bits (slots p)) (y : A)
    (z : Box A n L) (d : Digits b × Bool × Bool) (c : Digits 2) :
    Msg T (VarSym A T p n L) b :=
  localRow (cap p n L) q (chooseWord p y r u (unbox z)) (some (.x (.Y none))) d c

theorem convert_ok (hm : 0 < m) (φ : I ↪ Bus A m)
    (ψ : Bits (span p t) ↪ Bus T m)
    (v : Bits t → Test I) (y : I) (x : Fields (span p t) b)
    (c : Digits 2) (i : Fin m) (z : Box A n L)
    (hz : unbox z = translate (symbol φ i) (v (ReflectWord.coin t (slots p) x.1).2.1)) :
    let e := ReflectWord.coin t (slots p) x.1
    convert p (ψ x.1 i) e.1 e.2.2 (φ y i) z x.2 c =
      broadcast (injectLetter p hm φ) ψ (reflection p v y) (phasePin p I t n L) x c i := by
  rw [← localRow_ok]
  simp only [reflection_eq,convert,hz]
  have h : symbol (injectLetter p hm φ) i = letter (symbol φ i) p := rfl
  rw [h,choose_ok]
  rfl

variable {r : ℕ} (P : Draw.Plan r k O) (name : Draw.Gamma → P.Native)
    (v : Bits P.t → Test P.Native) (hv : ∀ z, Test.Bounded k L (v z))
    (f : Draw.Parameters P.m P.t → Bits k → Runtime.Arithmetic P.Native P.m k L)
    (hf : ∀ a w i, unbox ((f a w).1 i) = Probe.arithmeticColumn P i.val a w)
    (V : Bits (fullWidth P) → Test P.Alphabet)
    (hV : ∀ z, Test.Bounded k L (V z))

abbrev localAlphabet : P.Alphabet ↪ Bus (P.Native ⊕ Cell) P.m :=
  layout _ P.pos (le_refl _)

include hf hV in
theorem localBuild (he : V = P.full name (Probe.internal P v))
    (z : Bits (fullWidth P)) (i : Fin P.m) :
    unbox (Runtime.pack k L (Runtime.showAt P.pos i.val (Runtime.build name v hv f z))) =
      translate (symbol (localAlphabet P) i) (V z) := by
  have e : symbol (localAlphabet P) i = Probe.lamp P.Native (m:=P.m) i.val := by
    funext x
    cases x <;> rfl
  have e' : Probe.columns P name v i.val z =
      translate (symbol (localAlphabet P) i) (V z) := by
    rw [e,he,Probe.columns_ok]
  rw [Runtime.build_ok P name v hv f hf,e',
    Runtime.pack_eq _ (translated_bound _ _ (hV _)),unbox_enclose]

def code : Bits (span p (fullWidth P)) ↪ Bus (NameCol P.t k (slots p)) P.m :=
  (orderTape p (fullWidth P)).toEmbedding.trans (occurrence P.pos P.t k _)

def emitCol (a : NameCol t k (slots p)) (y : A)
    (z : Box A k L) (d : Digits b × Bool × Bool) (c : Digits 2) :=
  convert p a a.1.1 a.1.2.1 y z d c

include hf hV in
theorem emitCol_ok (he : V = P.full name (Probe.internal P v)) (j : P.Native)
    (x : Fields (span p (fullWidth P)) b) (c : Digits 2) (i : Fin P.m) :
    let a := orderTape p (fullWidth P) x.1
    let z := (separate (fullWidth P) (slots p) a).2.1
    let u := split P.m P.t k (slots p) a
    emitCol p (u.1,u.2 i) (.inl j : P.Native ⊕ Cell)
      (Runtime.pack k L (Runtime.showAt P.pos i.val (Runtime.build name v hv f z))) x.2 c =
    broadcast (injectLetter p P.pos (localAlphabet P)) (code p P)
      (reflection p V (.inl j)) (phasePin p _ _ k L) x c i := by
  have eq : separate (fullWidth P) (slots p) (orderTape p _ x.1) =
      ReflectWord.coin (fullWidth P) (slots p) x.1 := (separate _ _).apply_symm_apply _
  have q := convert_ok p P.pos (localAlphabet P) (code p P) V (.inl j) x c i
    _ (localBuild P name v hv f hf V hV he (ReflectWord.coin _ _ x.1).2.1 i)
  rw [← eq] at q
  exact q

end LinearTest.Time.Clock
