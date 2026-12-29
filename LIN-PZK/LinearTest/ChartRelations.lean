import LinearTest.ChartSequence
import LinearTest.Test

/-! # From permutation assignments satisfying fixed relations to group models -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators Matrix
open Words

variable {Γ R : Type} [Group Γ] (a : R → Γ)
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ} (Y : ∀ i, R → Perm (X i))

def Laws (l : Filter ℕ) :=
  ∀ w : Test.W R, word (Atom.orient a) w = 1 →
    Close l (fun i => word (Atom.orient (Y i)) w) (fun _ => 1)

def read {U : Type} (V : R → Perm U) (w : Test.W R) := (word (Atom.orient V) w)⁻¹

theorem represents (ha : Subgroup.closure (Set.range a) = ⊤) :
    Function.Surjective (word (Atom.orient a)) := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range a) := ha.symm ▸ Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨[(i,true)],by simp [Atom.orient,word]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u++v, MarkerWord.append ..⟩
  | inv x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨Test.inv u,Test.inv_eval ..⟩

theorem equal_words (hl : Laws a Y l) (u v : Test.W R)
    (he : word (Atom.orient a) u = word (Atom.orient a) v) :
    Close l (fun i => word (Atom.orient (Y i)) u) (fun i => word (Atom.orient (Y i)) v) := by
  have h := hl (u ++ Test.inv v) (by rw [MarkerWord.append,Test.inv_eval,he,mul_inv_cancel])
  apply Close.cancel (c := fun i => (word (Atom.orient (Y i)) v)⁻¹)
  simpa only [MarkerWord.append,Test.inv_eval,mul_inv_cancel] using h

theorem word_model (ha : Subgroup.closure (Set.range a) = ⊤) (hl : Laws a Y l) :
    ∃ σ : ∀ i, Γ → Perm (X i), Model σ l ∧
    ∀ w : Test.W R, Close l (fun i => read (Y i) w) (fun i => σ i ((word (Atom.orient a) w)⁻¹)) := by
  choose u hu using represents a ha
  let σ i g := word (Atom.orient (Y i)) (u g)
  refine ⟨σ,?_,?_⟩
  · intro g k
    have ht := equal_words a Y hl (u g ++ u k) (u (g*k)) (by rw [MarkerWord.append,hu,hu,hu])
    simpa only [MarkerWord.append] using ht
  · intro w
    have ht := equal_words a Y hl (Test.inv w) (u ((word (Atom.orient a) w)⁻¹))
      (by rw [Test.inv_eval,hu])
    simpa only [Test.inv_eval] using ht

end LinearTest.ChartsRecovery
