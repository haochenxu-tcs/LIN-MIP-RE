import IndexedHonest

/-! ## Encoding arbitrary source tables, including unused address slots -/
noncomputable section
namespace PZK.IndexedTape.Plan
open LinearTest LinearTest.ChartsRecovery LinearTest.Table8 LinearTest.Parity
open scoped Classical

variable {K F : Type} {n M : ℕ} (P : Plan K F n)

theorem cast_inverse {s t : Style} (h : s = t) (v : Section M t) :
    cast h (cast h.symm v) = v := by subst t; rfl

theorem label_injective (h : Function.Injective (fun j => (P.key j,P.addr j))) :
    Function.Injective P.label := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have he : ((P.key i,a),P.addr i) = ((P.key j,b),P.addr j) := e
  exact Prod.ext (h (congrArg (fun z => (z.1.1,z.2)) he)) (congrArg (fun z => z.1.2) he)

def push (g : Tape.Tables layout P.bit M) : Tape.Tables layout P.target M := fun j =>
  if h : ∃ a, P.label a = j then
    cast (show P.bit.ty h.choose = P.target.ty j from
      (P.style h.choose.1).symm.trans (congrArg P.target.ty h.choose_spec)) (g h.choose)
  else fun _ => false

theorem back_push (h : Function.Injective P.label) (g : Tape.Tables layout P.bit M) :
    P.back (P.push g) = g := by
  funext j
  have he : ∃ a, P.label a = P.label j := ⟨j,rfl⟩
  rw [back,push,dif_pos he]
  have ha : he.choose = j := h he.choose_spec
  have hh (k : P.bit.J) (h0 : k = j) (h1 : P.bit.ty k = P.target.ty (P.label j)) :
      cast (P.style j.1) (cast h1 (g k)) = g j := by
    subst k
    exact cast_inverse (P.style j.1) _
  exact hh _ ha _

def encode (g : Tape.Tables layout P.source M) : Tape.Tables layout P.target M :=
  P.push (pack layout P.source dec enc g)

theorem decode_encode (h : Function.Injective P.label) (g : Tape.Tables layout P.source M) :
    P.decode (P.encode g) = g := by
  rw [decode,encode,P.back_push h]
  exact unpack_pack _ _ _ _ enc_dec g

theorem encode_law [NeZero M] (h : Function.Injective P.label) (g : Tape.Tables layout P.source M) :
    joint layout P.target M (P.encode g) = joint layout P.source M g := by
  rw [P.decode_law,P.decode_encode h]

theorem mask_game [Group F] [Fintype K] [Fintype F] [NeZero M]
    (p : ℕ) [Fact p.Prime] (hp : (2 : ZMod p) ≠ 0) (h : Function.Injective P.label)
    (g : Tape.Tables layout P.source M) (hg : joint layout P.source M g = 0)
    {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) [Fintype H] :
    Game.ArityFour (P.maskGame p e H) ∧ Game.attained (P.maskGame p e H) :=
  ⟨P.mask_arity p e H,P.mask_attained p hp (P.encode g) ((P.encode_law h g).trans hg) e H⟩

end PZK.IndexedTape.Plan
