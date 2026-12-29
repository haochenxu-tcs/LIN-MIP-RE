import DummyFamily
import InputBlock
import Recovery.TimeLayout

/-!
# The external name fits in the compressed tape

For any one generator the full row of sparse products contains a
distinct raw word for each second factor. This lower bound on support
makes room for all bit planes in the resulting compressed tape.
-/

noncomputable section
namespace PZK.Input.Index.Block
open LinearTest LinearTest.Parity LinearTest.Test SparseOp Multiply Finset
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
set_option Elab.async false

theorem middle {I : Type} {a b c : ℕ} (u : Bits a → Test I)
    (v : Bits b → Test I) (w : Bits c → Test I) (y : Bits b) :
    v y ∈ univ.image (Draw.mix u (Draw.mix v w)) := by
  refine mem_image.mpr ⟨(Draw.flip _).symm (false,(Draw.divide _ _).symm
    (fun _ => false,(Draw.flip _).symm (true,(Draw.divide _ _).symm (y,fun _ => false)))),
    mem_univ _,?_⟩
  simp [Draw.mix]

variable {H : Type} {p L s : ℕ} [Fact p.Prime] (D : Block H p L s) (w : Instance)

theorem lower_support : Fintype.card (Group w) ≤ TestResample.m (D.tests w) := by
  let b : Generator := ⟨Draw.choose (fun _ => false),Set.mem_range_self _⟩
  let f : Group w → Test (IndexedTape.Letter Key (Group w) H) :=
    fun g => .raw (mulWord (IndexedTape.ext Key H) (gen w b) g)
  have hf : Function.Injective f := by
    intro g h he
    have hr : IndexedTape.ext Key H g = IndexedTape.ext Key H h :=
      congrArg Prod.fst (List.cons.inj (List.cons.inj (Test.raw.inj he)).2).1
    exact Sum.inr.inj (Sum.inl.inj (Option.some.inj hr))
  rw [← card_univ,← card_image_of_injective univ hf]
  apply card_le_card
  intro u hu
  obtain ⟨g,_,rfl⟩ := mem_image.mp hu
  have h := middle (D.v w)
    (Deck.tape (slots w) (Deck.entry (IndexedTape.ext Key H) (gen w) (D.name w)
      (addresses w) (factors w))) (masks w H p) (slots w (.inl (b,g)))
  rw [Deck.tape_slot] at h
  exact h

def compressed := Nat.clog 2 (TestResample.m (D.tests w)) + 1

theorem enough : Address.level w.m + 1 ≤ D.compressed w := by
  have hl := D.lower_support w
  rw [AddressGroup.card_E,Address.count] at hl
  have h : 2 ^ (8 * Address.level w.m) ≤ 2 ^ Nat.clog 2 (TestResample.m (D.tests w)) :=
    le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 168))
      (hl.trans (Nat.le_pow_clog (by decide) _))
  have h₁ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  unfold compressed
  omega

abbrev Symbols (H : Type) := BitGame.Name (Draw.Ground 8) Dummy.J H ⊕ Time.Cell

def alphabet : IndexedTape.Letter Key (Group w) H ↪
    Time.Bus (Symbols H) (Time.Encode.span p (D.compressed w)) :=
  (Dummy.alphabet H w).symm.toEmbedding.trans
    (Time.layout _ (Nat.succ_pos _) ((D.enough w).trans
      ((Nat.le_add_right _ _).trans (Nat.le_succ _))))

theorem internal_bit (j : BitGame.Name (Draw.Ground 8) Dummy.J H) (k) :
    D.alphabet w (Dummy.incl w j) k = .inl j := by
  rcases j with _ | (g | a) <;> rfl

theorem external_bit (g : Group w) (k) :
    D.alphabet w (IndexedTape.ext Key H g) k = .inr (Time.plane g.val k.val) := rfl

end PZK.Input.Index.Block
