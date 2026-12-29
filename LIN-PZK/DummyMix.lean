import DummyPoints
import DummyFixed
import InputBlock
import WordRecovery
import SparseFrame

/-!
## Separating the estimates for the point and product tests

The two samplers are evaluated in the same representation, retaining
the structural tests and all arithmetic tests for point extraction.
-/

noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest Parity Test Finset Filter Multiply SparseOp
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

section
variable {I : ℕ → Type} {a b c : ℕ → ℕ} {l : Filter ℕ}
  (f : ∀ i, I i → ℝ) (hf : ∀ i x, 0 ≤ f i x)

theorem split_mean {I : ℕ → Type} (f : ∀ i, Test (I i) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (u : ∀ i, Bits (a i) → Test (I i)) (v : ∀ i, Bits (b i) → Test (I i))
    (h : Tendsto (fun i => 𝔼 z, f i (Draw.mix (u i) (v i) z)) l (𝓝 0)) :
    Tendsto (fun i => 𝔼 z, f i (u i z)) l (𝓝 0) ∧
    Tendsto (fun i => 𝔼 z, f i (v i z)) l (𝓝 0) := by
  have h₂ := h.const_mul 2
  rw [mul_zero] at h₂
  refine ⟨squeeze_zero (fun _ => expect_nonneg fun _ _ => hf _ _) ?_ h₂,
    squeeze_zero (fun _ => expect_nonneg fun _ _ => hf _ _)
    (fun i => Draw.mix_right_le _ _ (f i) (hf i)) h₂⟩
  intro i
  rw [Draw.mix_eval]
  linarith only [expect_nonneg (s:=univ) (f:=fun z => f i (v i z)) (fun _ _ => hf i _)]

theorem combine_mean {I : ℕ → Type} (f : ∀ i, Test (I i) → ℝ)
    (u : ∀ i, Bits (a i) → Test (I i)) (v : ∀ i, Bits (b i) → Test (I i))
    (hu : Tendsto (fun i => 𝔼 z, f i (u i z)) l (𝓝 0))
    (hv : Tendsto (fun i => 𝔼 z, f i (v i z)) l (𝓝 0)) :
    Tendsto (fun i => 𝔼 z, f i (Draw.mix (u i) (v i) z)) l (𝓝 0) := by
  simpa only [Draw.mix_eval,zero_add,zero_div] using (hu.add hv).div_const 2

end

variable {H : Type} [Fintype H] {p : ℕ} [Fact p.Prime]
  (A : Hon.System 8 0 J H)
  (w : ℕ → Instance)

abbrev Retained (p : ℕ) (u : Instance) := Draw.mix (tests A u) (masks u (Hon.Aux 8 J H) p)

def deck (u : Instance) := Deck.tape (slots u) (Deck.entry
  (IndexedTape.ext Key (Hon.Aux 8 J H)) (gen u)
  (fun b => incl u (Hon.extName b)) (addresses u) (factors u))

omit [Fact p.Prime] in
theorem length_retained (u : Instance) (z) :
    Test.Bounded (width*101) (IndexedTape.Plan.length p (size A)) (Retained A p u z) := by
  have h := (plan u).suite_bounded p (coins u) (slots u) (gen u)
    (fun b => incl u (Hon.extName b)) (addresses u) (factors u) (tests A u) (bounded A u)
  unfold Retained
  apply Draw.mix_all _ _ z
  · intro t
    specialize h ((Draw.flip _).symm (true,(Draw.divide _ _).symm (t,fun _ => false)))
    simpa only [IndexedTape.Plan.suite,Draw.mix,Equiv.apply_symm_apply,ite_true] using h
  · intro t
    specialize h ((Draw.flip _).symm (false,(Draw.divide _ _).symm (fun _ => false,
      (Draw.flip _).symm (false,(Draw.divide _ _).symm (fun _ => false,t)))))
    simpa [IndexedTape.Plan.suite,Draw.mix] using h

abbrev Data (H : Type) (p : ℕ) (u : Instance) :=
  Suite.Native (Hon.Aux 8 J H) p u

def restricted (u : Instance) (R : Data H p u) :
    ReflectSL.Native (structural u A).Alphabet p where
  n := R.n
  finite := R.finite
  decEq := R.decEq
  positive := R.positive
  Y := R.Y ∘ Option.map (Prod.map (Sum.map (embed u) id) id)
  involutive _ := R.involutive _

theorem separate (R : ∀ i, Data H p (w i))
    (h : Tendsto (fun i => ReflectSL.error (R i) (fun b => Test.compile p none
      (Draw.mix (tests A (w i))
        (Draw.mix (deck (H:=H) (w i)) (masks (w i) (Hon.Aux 8 J H) p)) b))) atTop (𝓝 0)) :
    Tendsto (fun i => ReflectSL.error (R i) (fun b => Test.compile p none
      (Retained A p (w i) b))) atTop (𝓝 0) ∧
    Tendsto (fun i => ReflectSL.error (R i) (fun b => Test.compile p none
      (deck (H:=H) (w i) b))) atTop (𝓝 0) := by
  let f := fun i => TestResample.cost p none (R i)
  have hnn : ∀ i x, 0 ≤ f i x := fun i x => TestResample.nn _ _ _ _
  obtain ⟨ht,hm⟩ := split_mean f hnn (fun i => tests A (w i)) (fun i =>
    Draw.mix (deck (H:=H) (w i)) (masks (w i) (Hon.Aux 8 J H) p)) h
  obtain ⟨hd,hq⟩ := split_mean f hnn (fun i => deck (H:=H) (w i))
    (fun i => masks (w i) (Hon.Aux 8 J H) p) hm
  exact ⟨combine_mean f (fun i => tests A (w i))
    (fun i => masks (w i) (Hon.Aux 8 J H) p) ht hq,hd⟩

end PZK.Input.Index.Dummy
