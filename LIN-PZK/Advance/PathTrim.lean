import Advance.ExpandNormal
import Advance.QuotRestrict

/-! # A second simultaneous thinning for conjugation and word relations

The edited maps are held fixed during this step. The retained sets still
cover asymptotically all vertices. No uniform positive mass of an individual
component is required. -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass
open scoped Classical Topology BigOperators

variable {Γ I : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T R : Tower a h X l}

structure Refines (T R : Tower a h X l) : Prop where
  sub : ∀ i, (R.S i).K ⊆ (T.S i).K
  same : ∀ i, (R.S i).π = (T.S i).π

theorem Refines.tracks (r : Refines T R) {p : ∀ i, X i → ℝ}
    (h : T.Tracks p) : R.Tracks p := by
  intro δ hδ
  filter_upwards [h δ hδ] with i hi
  exact fun A => hi ⟨A.val,r.sub i A.property⟩

theorem Refines.normalize (r : Refines T R) {U : ∀ i, Perm (X i)}
    (h : T.Normalizes U) : R.Normalizes U := by
  unfold Tower.Normalizes Tower.Conjugates
  simp_rw [r.same]
  exact h

theorem refine_costs (T : Tower a h X l) (hl : l ≤ atTop)
    {D : Type} [Countable D] (p q : D → ∀ i, Perm (X i))
    (he : ∀ j, Near l (p j) (q j)) :
    ∃ R, Refines T R ∧ ∀ j, R.Tracks (fun i => mismatch (p j i) (q j i)) := by
  let F := fun j i => mismatch (p j i) (q j i)
  have ht (j) : Tendsto (fun i => 𝔼 x, F j i x) l (𝓝 0) := by
    unfold F
    simp_rw [mismatch_distance]
    exact he j
  obtain ⟨K,hs,hk,hu⟩ := thin hl (fun i => (T.S i).K) (fun i => (T.S i).disj)
    (fun i => (T.S i).ne) T.cover F (fun _ _ => mismatch_nn _ _) ht
  let S : ∀ i, Stage a h (X i) := fun i => {
    K := K i, π := (T.S i).π
    disj := fun _ hx _ hy => (T.S i).disj (hs i hx) (hs i hy)
    ne := fun A hA => (T.S i).ne A (hs i hA)
    stable := fun g A hA => (T.S i).stable g A (hs i hA)
    exp := fun A hA => (T.S i).exp A (hs i hA) }
  have hm (g k : Γ) : Uniform l (fun i A =>
      d ((S i).action A g * (S i).action A k) ((S i).action A (g*k))) := by
    intro δ hδ
    filter_upwards [T.mult g k δ hδ] with i hi
    exact fun A => hi ⟨A.val,hs i A.property⟩
  exact ⟨⟨S,hk,hm⟩,⟨hs,fun _ => rfl⟩,hu⟩

def Intertwines (T : Tower a h X l) (U : ∀ i, Perm (X i)) : Prop :=
  ∀ j, ∃ g, T.Tracks (fun i => mismatch (U i * (T.S i).π (a j)) ((T.S i).π g * U i))

def Both (T : Tower a h X l) (U : ∀ i, Perm (X i)) :=
  Intertwines T U ∧ Intertwines T (fun i => (U i)⁻¹)

structure Controlled {D : Type} (T : Tower a h X l) (U : D → ∀ i, Perm (X i)) : Prop where
  words : ∀ d, Both T (U d)
  equal : ∀ d e, Near l (U d) (U e) → T.Tracks (fun i => mismatch (U d i) (U e i))
  trivial : ∀ d, Near l (U d) (fun _ => 1) → T.Tracks (fun i => mismatch (U d i) 1)

theorem control_costs (T : Tower a h X l) (hl : l ≤ atTop)
    {D : Type} [Countable D] (U : D → ∀ i, Perm (X i))
    (hn : ∀ d, T.Normalizes (U d)) :
    ∃ R, Refines T R ∧ Controlled R U := by
  let V := fun (d : D) (b : Bool) i => if b then (U d i)⁻¹ else U d i
  have hV (d : D) (b : Bool) : T.Conjugates (V d b) := by
    cases b
    · exact (hn d).1
    · exact (hn d).2
  choose g hg using fun d b j => hV d b j
  let E := {z : D × D // Near l (U z.1) (U z.2)}
  let F := {z : D // Near l (U z) (fun _ => 1)}
  let p : (D × Bool × I) ⊕ E ⊕ F → ∀ i, Perm (X i) := Sum.elim
    (fun z i => V z.1 z.2.1 i * (T.S i).π (a z.2.2)) (Sum.elim
      (fun z => U z.val.1) (fun z => U z.val))
  let q : (D × Bool × I) ⊕ E ⊕ F → ∀ i, Perm (X i) := Sum.elim
    (fun z i => (T.S i).π (g z.1 z.2.1 z.2.2) * V z.1 z.2.1 i) (Sum.elim
      (fun z => U z.val.2) (fun _ _ => 1))
  have he (z) : Near l (p z) (q z) := by
    rcases z with z|z|z
    · exact hg z.1 z.2.1 z.2.2
    · exact z.property
    · exact z.property
  obtain ⟨R,hr,ht⟩ := refine_costs T hl p q he
  have hi (d : D) (b : Bool) : Intertwines R (V d b) := by
    intro j
    refine ⟨g d b j,?_⟩
    simp_rw [hr.same]
    exact ht (.inl (d,b,j))
  exact ⟨R,hr,fun d => ⟨hi d false,hi d true⟩,fun d e hde => ht (.inr (.inl ⟨(d,e),hde⟩)),
    fun d hd => ht (.inr (.inr ⟨d,hd⟩))⟩

end LinearTest.Path
