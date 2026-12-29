import Recovery.TimeTape
import Recovery.TimeProbe

/-! # The native external block in the same column layout as the mask compiler -/
noncomputable section
namespace LinearTest.Time.Probe
open Parity
open Encode (translate)

variable {I J : Type} {a b m : ℕ}

theorem translate_mix (f : I → J) (u : Bits a → Test I) (v : Bits b → Test I)
    (x : Bits (a+b+1)) :
    translate f (Draw.mix u v x) = Draw.mix (translate f ∘ u) (translate f ∘ v) x := by
  simp only [Draw.mix,Function.comp_apply]
  split <;> rfl

theorem translate_right (f : I → J) (e : Draw.GroupAt m → I) (g : Draw.GroupAt m)
    (x : Bits (9*m)) :
    translate f (Draw.right e g x) = Draw.right (f ∘ e) g x := by
  unfold Draw.right
  cases Draw.draw x <;> rfl

theorem translate_pair (f : I → J) (e : Draw.GroupAt m → I) (x y : Bits (9*m)) :
    translate f (Draw.both e x y) = Draw.both (f ∘ e) x y := by
  unfold Draw.both
  cases Draw.draw x with
  | none => rfl
  | some g => exact translate_right _ _ _ _

theorem translate_block (f : I → J) (e : Draw.GroupAt m → I) (name : Draw.Gamma → I)
    (z : Bits (Draw.length m)) :
    translate f (Draw.block e name Draw.choose (Draw.generator m) z) =
      Draw.block (f ∘ e) (f ∘ name) Draw.choose (Draw.generator m) z := by
  have hp (x : Bits (9*m+9*m)) :
      translate f ((Draw.joinTests (Draw.both e)) x) =
        Draw.joinTests (Draw.both (f ∘ e)) x := translate_pair _ _ _ _
  have hq (x : Bits (m+9*m)) :
      translate f ((Draw.joinTests (Draw.powers e (Draw.generator m))) x) =
        Draw.joinTests (Draw.powers (f ∘ e) (Draw.generator m)) x := translate_right _ _ _ _
  have hr (x : Bits (4+9*m)) :
      translate f ((Draw.joinTests (Draw.fixedGen e Draw.choose)) x) =
        Draw.joinTests (Draw.fixedGen (f ∘ e) Draw.choose) x := translate_right _ _ _ _
  have hs (x : Bits 4) :
      translate f (Draw.anchor e name Draw.choose x) =
        Draw.anchor (f ∘ e) (f ∘ name) Draw.choose x := rfl
  unfold Draw.block
  simp only [Draw.mix]
  split <;> split
  · exact hp _
  · exact hq _
  · exact hr _
  · exact hs _

def externalColumn (name : Draw.Gamma → I) (d : ℕ) : Time.Name m → I ⊕ Cell :=
  Sum.elim (fun g => .inl (name g)) (fun x => .inr (plane x d))

theorem ext_column (name : Draw.Gamma → I) (hm : 0 < m) (d : ℕ) (z : Bits (Draw.length m)) :
    translate (lamp I d)
      (Draw.block Sum.inr (fun g => Sum.inl (name g)) Draw.choose (Draw.generator m) z) =
      translate (externalColumn name d) (blockScan m z) := by
  rw [block_ok hm,translate_block,translate_block]
  rfl

end LinearTest.Time.Probe
