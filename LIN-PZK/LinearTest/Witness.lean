import LinearTest.Flat
import LinearTest.ComplexPR
import Mathlib.Computability.Halting

/-!
# A uniform natural-number witness for a strict value cut

The first two numbers specify the predecessors of the local dimensions.
The third field is a single finite list of exact complex rational entries.
The addresses include the question and answer. Thus a repeated question,
even on a different tape, always uses the very same matrix.
-/
noncomputable section
namespace LinearTest.Flat
open RationalPR Encodable

abbrev Address := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Witness := ℕ × ℕ × Tape

def array (z : ℕ → ℂ) : Data where
  state i j k l := z (encode ((0,i,j,k,l) : Address))
  alice r a i j := z (encode ((1,r,a,i,j) : Address))
  bob v b i j := z (encode ((2,v,b.toNat,i,j) : Address))

theorem array_onto : Function.Surjective array := by
  intro D
  let g : Address → ℂ := fun p =>
    let (t,i,j,k,l) := p
    if t = 0 then D.state i j k l else
    if t = 1 then D.alice i j k l else D.bob i (j == 1) k l
  let z := Function.extend encode g (fun _ => 0)
  have hz (p : Address) : z (encode p) = g p :=
    encode_injective.extend_apply g _ _
  have hs : (array z).state = D.state := by
    funext i j k l
    simp only [array, hz]
    rfl
  have ha : (array z).alice = D.alice := by
    funext r a i j
    simp only [array, hz]
    rfl
  have hb : (array z).bob = D.bob := by
    funext v b i j
    simp only [array, hz]
    cases b <;> rfl
  exact ⟨z,by rw [← show Data.mk (array z).state (array z).alice (array z).bob = array z from rfl,
    hs,ha,hb]⟩

def Cert (T : Table) (q : ℝ) (w : Witness) : Prop :=
  Pass T q (w.1+1) (w.2.1+1) (array (read w.2.2))

variable {X Y : Type} [Primcodable X] [Primcodable Y]

/-- Actual unbounded minimization over *one* number. For an arbitrary
nonempty primitively encodable type, failed decodes can use the same
fixed fallback. Every valid witness has an index. -/
theorem exists_re {Y : Type} [Primcodable Y] [Nonempty Y] {b : X × Y → Bool}
    (hb : Computable b) : REPred (fun x => ∃ w, b (x,w) = true) := by
  let y₀ := Classical.arbitrary Y
  let g : ℕ → Y := fun n => (decode n).getD y₀
  have hg : Primrec g := Primrec.option_getD.comp Primrec.decode (.const _)
  have hg' : Function.Surjective g := fun y =>
    ⟨encode y, by simp [g,encodek]⟩
  have hc : Computable₂ (fun x n => b (x,g n)) :=
    (hb.comp (Computable.fst.pair (hg.to_comp.comp .snd))).to₂
  refine (Partrec.rfind hc.partrec₂).dom_re.of_eq ?_
  intro x
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n,hn,_⟩
    exact ⟨g n, by simpa using hn⟩
  · rintro ⟨w, hw⟩
    obtain ⟨n,rfl⟩ := hg' w
    exact ⟨n, by simpa using hw, fun _ => trivial⟩

end LinearTest.Flat
