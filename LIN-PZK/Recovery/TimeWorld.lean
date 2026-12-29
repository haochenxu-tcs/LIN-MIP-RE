import Recovery.TimeFull
import Recovery.TimeBlock
import LinearTest.DrawRoster

/-! # All native test columns on the very same random tape
Structural tests are given in the internal alphabet and use the
promotion of DrawRoster. Matrix product, power and rejection branches
use the same blockScan as the stand-alone sampler. The third family is
assembled from the acceptance bit, the fixed list of ports and six sites.
-/
noncomputable section
namespace LinearTest.Time.Probe
open Parity
open Encode (translate fullWidth)

variable {m d r k : ℕ} {I O : Type}

theorem plane_zero (h : m ≤ d) (g : Mat m) : plane g d = fun _ _ => false := by
  funext i j
  exact Nat.testBit_lt_two_pow ((g i j).val_lt.trans_le (Nat.pow_le_pow_right (by decide) h))

theorem promote_column (m d : ℕ) (v : Test I) :
    translate (lamp I d) (Draw.promote m v) = translate (Sum.inl : I → I ⊕ Cell) v := by
  cases v <;> simp [Draw.promote,Draw.Label,translate,Test.rename,Encode.annotate,Encode.word,
    Encode.entry,Function.comp_def,lamp]

variable (P : Draw.Plan r k O) (name : Draw.Gamma → P.Native)
    (v : Bits P.t → Test P.Native)

def internal : P.Base := fun z => Draw.promote P.m (v z)

def arithmeticColumn (d : ℕ) (a : Draw.Parameters P.m P.t) (w : Bits k) :=
  render P.H (P.ports a) w (P.accept a w)
    (fun s => letter (s.elim 0 (Draw.site P.E (Draw.address P.m a.1)
      (Draw.address P.m a.2.1))) d)

def rest (d : ℕ) : Bits (P.m + (P.m + Draw.suffix P.t k)) → Test (P.Native ⊕ Cell) :=
  Draw.joinTests fun x => Draw.joinTests fun y =>
    Draw.mix (fun z => translate Sum.inl (v z))
      (Draw.joinTests fun z s => arithmeticColumn P d (x,y,z) s)

theorem rest_ok (d : ℕ) (z : Bits (P.m + (P.m + Draw.suffix P.t k))) :
    translate (lamp _ d) (P.remaining (internal P v) z) = rest P v d z := by
  unfold Draw.Plan.remaining Draw.sampler rest Draw.joinTests
  rw [translate_mix]
  congr 1
  · funext a
    exact promote_column _ _ _
  · funext a
    exact plan_projection P _ _ _

def columns (d : ℕ) : Bits (fullWidth P) → Test (P.Native ⊕ Cell) :=
  Draw.mix (fun z => translate (externalColumn name d) (blockScan P.m z)) (rest P v d)

theorem columns_ok (d : ℕ) (z : Bits (fullWidth P)) :
    translate (lamp _ d) (P.full name (internal P v) z) = columns P name v d z := by
  unfold Draw.Plan.full Draw.anchored Draw.adjoin columns
  rw [translate_mix]
  congr 1
  · funext a
    exact ext_column _ P.pos _ _
  · funext a
    exact rest_ok P v d a

theorem symbols_ok (p : ℕ) [Fact p.Prime] (i : Fin (Encode.span p (fullWidth P)))
    (z : Bits (fullWidth P)) :
    translate (Encode.symbol (Encode.alphabet P p) i) (P.full name (internal P v) z) =
      columns P name v i.val z := by
  rw [← columns_ok]
  have he : Encode.symbol (Encode.alphabet P p) i = lamp P.Native (m:=P.m) i.val := by
    funext x
    cases x <;> rfl
  rw [he]

end LinearTest.Time.Probe
