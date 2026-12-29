import Advance.PathLaws
import Advance.PathAll

/-! # Simultaneous consequences for a countably generated limit

For each fixed word all matched paths work, including those going through
cells of vanishing relative mass. Equations here are exact equations in
finite groups and involve every label at once. -/
noncomputable section
set_option maxHeartbeats 250000
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage Test Atom
open Words (word)
open scoped Classical Topology

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ} [l.IsCountablyGenerated]
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}

namespace Network
variable (N : Network T U δ) {v w : W D}

def error (i : ℕ) (w : W D) (A B : (T.S i).Cell) (x : (N.G.L i A).H) :=
  metric (Function.Embedding.subtype _) (Function.Embedding.subtype _) (execute U w i)
    ((N.G.L i A).u x) ((N.G.L i B).u (N.arrow i w A B x))

include N

theorem all_iso (w : W D) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B → IsIso (N.arrow i w A B) := by
  apply all_pairs
  intro r hr A B hp
  exact (N.transported hr hp).iso

theorem all_small (w : W D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      ∀ x, N.error i w A B x < ε := by
  apply all_pairs
  intro r hr A B hp
  exact (N.transported hr hp).forward.uniform he

theorem all_composition (v w : W D) :
    ∀ᶠ i in l, ∀ A B C,
      (T.S i).Chain (U i) (δ i) v A B ∧ (T.S i).Chain (U i) (δ i) w B C →
        N.arrow i (w ++ v) A C = N.arrow i w B C ∘ N.arrow i v A B := by
  apply all_triples
  intro r hr A B C hp
  exact N.composition hr (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)

theorem all_endpoints (he : Tower.EqualAtLimit l U v w) :
    ∀ᶠ i in l, ∀ A B C,
      (T.S i).Chain (U i) (δ i) v A B ∧ (T.S i).Chain (U i) (δ i) w A C → B = C := by
  apply all_triples
  intro r hr A B C hp
  exact N.endpoints hr (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2) he

theorem all_congruent (he : Tower.EqualAtLimit l U v w) :
    ∀ᶠ i in l, ∀ A B,
      (T.S i).Chain (U i) (δ i) v A B ∧ (T.S i).Chain (U i) (δ i) w A B →
        N.arrow i v A B = N.arrow i w A B := by
  apply all_pairs
  intro r hr A B hp
  exact N.congruent hr (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2) he

theorem all_returns (he : Tower.Returns l U w) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      B = A ∧ N.arrow i w A A = id := by
  have hi : ∀ᶠ i in l, ∀ A, (T.S i).Chain (U i) (δ i) w A A → N.arrow i w A A = id := by
    apply all_of_sequences
    intro r hr A hp
    exact N.identity hr hp he
  filter_upwards [hi,N.all_endpoints (v:=w) (w:=[]) he] with i hi he'
  intro A B hp
  have heq := he' A B A ⟨hp,rfl⟩
  exact ⟨heq,hi A (heq ▸ hp)⟩

theorem all_inverse (w : W D) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      Function.LeftInverse (N.arrow i (Test.inv w) B A) (N.arrow i w A B) := by
  apply all_pairs
  intro r hr A B hp
  have hi := (N.transported hr hp).inverse
  have he : (fun i => (along (execute U w) r i)⁻¹) = along (execute U (Test.inv w)) r := by
    funext i
    exact (Test.inv_eval _ _).symm
  rw [he] at hi
  exact hi

end Network
end LinearTest.Path
