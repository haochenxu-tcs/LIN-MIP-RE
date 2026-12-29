import LinearTest.RepairPotential

/-! # Original corner incidences and the orbit-pruning process (P §4)

A flag specifies a corner and one of its two directed incident panels.
Swap crosses this panel and flip stays at the corner. Only unerased
corners need to close into triangles. Directed panel labels allow parallel
edges. No restriction to a genuine triangular complex is made here.
-/
noncomputable section
namespace LinearTest.Pruning
open Finset Repair
open scoped BigOperators Classical

structure Corners (F V E : Type) where
  base : F → V
  edge : F → E
  swap : Equiv.Perm F
  flip : Equiv.Perm F
  erased : F → Prop
  swap_sq : Function.Involutive swap
  flip_sq : Function.Involutive flip
  base_flip : ∀ i, base (flip i) = base i
  edge_base : ∀ {i j}, edge i = edge j → base i = base j
  edge_head : ∀ {i j}, edge i = edge j → base (swap i) = base (swap j)
  third : ∀ i, ¬erased i → base (swap (flip (swap i))) = base (swap (flip i))
  covered : Function.Surjective base

namespace Corners
variable {F V E : Type} (G : Corners F V E)

def head (i : F) := G.base (G.swap i)
@[simp] theorem head_swap (i : F) : G.head (G.swap i) = G.base i := by
  simp only [head,G.swap_sq i]

def Symm (R : Set E) : Prop := ∀ i, G.edge (G.swap i) ∈ R ↔ G.edge i ∈ R

def missing (B : Set V) (R : Set E) (i : F) : Prop :=
  G.edge i ∈ R ∨ G.base i ∈ B ∨ G.head i ∈ B

def lost (B : Set V) (R : Set E) (i : F) : Prop :=
  G.erased i ∨ G.missing B R i ∨ G.missing B R (G.flip i) ∨
    G.missing B R (G.flip (G.swap i))

/-- Witnesses for a missing incident edge immediately before removing a live vertex. -/
def witnessV (B : Set V) (R : Set E) (i : F) : Prop :=
  G.edge i ∈ R ∨ G.head i ∈ B

/-- Witnesses for a missing position immediately before removing a live edge. -/
def witnessE (B : Set V) (R : Set E) (i : F) : Prop :=
  G.erased i ∨ G.head (G.flip i) ∈ B ∨ G.edge (G.flip i) ∈ R ∨
    G.edge (G.flip (G.swap i)) ∈ R

theorem live_witness {B : Set V} {R : Set E} (i : F)
    (hi : ¬ G.missing B R i) (h : G.lost B R i) : G.witnessE B R i := by
  by_cases hm : G.erased i
  · exact Or.inl hm
  have ht : G.head (G.flip (G.swap i)) = G.head (G.flip i) := G.third i hm
  have hb : G.base (G.swap i) = G.head i := rfl
  simp only [lost,missing,witnessE,G.base_flip,ht,hb] at h hi ⊢
  tauto

variable [Fintype F]

def star (v : V) := univ.filter fun i => G.base i = v
def cell (e : E) := univ.filter fun i => G.edge i = e
def avg (v : V) (f : F → ℝ) := 𝔼 i ∈ G.star v, f i
def freq (e : E) (f : F → ℝ) := 𝔼 i ∈ G.cell e, f i
def rate (R : Set E) (v : V) := G.avg v (fun i => ind (G.edge i ∈ R))
def Bmass (B : Set V) := 𝔼 i, ind (G.base i ∈ B)
def Rmass (R : Set E) := 𝔼 i, ind (G.edge i ∈ R)
def error := 𝔼 i, ind (G.erased i)

@[simp] theorem mem_star {v : V} {i : F} : i ∈ G.star v ↔ G.base i = v := by simp [star]
@[simp] theorem mem_cell {e : E} {i : F} : i ∈ G.cell e ↔ G.edge i = e := by simp [cell]
theorem star_pos (v : V) : (G.star v).Nonempty :=
  let ⟨i,h⟩ := G.covered v
  ⟨i,G.mem_star.mpr h⟩

/-- One vertex batch or one directed-edge batch at a time. A batch may
be a full orbit, with both directions included for edges. The incident
mass of the new batch is at most 1/p per vertex. -/
inductive Reach (p v e : ℝ) : Set V → Set E → Prop
  | start : Reach p v e ∅ ∅
  | vertices {B B' R} (old : Reach p v e B R) (mono : B ⊆ B')
      (eligible : ∀ x ∈ B' \ B, v ≤ G.avg x (fun i => ind (G.missing B R i))) :
      Reach p v e B' R
  | edges {B R R'} (old : Reach p v e B R) (mono : R ⊆ R') (symm : G.Symm R')
      (priority : ∀ x ∉ B, G.avg x (fun i => ind (G.missing B R i)) < v)
      (live : ∀ i, G.edge i ∈ R' \ R → ¬ G.missing B R i)
      (eligible : ∀ a ∈ R' \ R, e ≤ G.freq a (fun i => ind (G.lost B R i)))
      (batch : ∀ x, G.rate (R' \ R) x ≤ 1/p) :
      Reach p v e B R'

variable {p v e : ℝ} {B : Set V} {R : Set E}

theorem monotoneV {B' : Set V} {R' : Set E} (hb : B ⊆ B') (hr : R ⊆ R') (x : V) :
    G.avg x (fun i => ind (G.witnessV B R i)) ≤
      G.avg x (fun i => ind (G.witnessV B' R' i)) :=
  expect_le_expect fun _ _ => ind_mono (Or.imp (fun h => hr h) (fun h => hb h))

theorem monotoneE {B' : Set V} {R' : Set E} (hb : B ⊆ B') (hr : R ⊆ R') (a : E) :
    G.freq a (fun i => ind (G.witnessE B R i)) ≤
      G.freq a (fun i => ind (G.witnessE B' R' i)) :=
  expect_le_expect fun _ _ => ind_mono (Or.imp id
    (Or.imp (fun h => hb h) (Or.imp (fun h => hr h) (fun h => hr h))))

theorem history (hp : 0 < p) (hv : 0 ≤ v) (h : G.Reach p v e B R) :
    G.Symm R ∧
    (∀ x, G.rate R x ≤ v + 1/p) ∧
    (∀ x ∈ B, v ≤ G.avg x (fun i => ind (G.witnessV B R i))) ∧
    (∀ a ∈ R, e ≤ G.freq a (fun i => ind (G.witnessE B R i))) := by
  induction h with
  | start =>
    refine ⟨fun _ => Iff.rfl,fun x => ?_,by simp,by simp⟩
    simp [rate,avg,ind]
    positivity
  | @vertices B B' R _ hB eligible ih =>
    refine ⟨ih.1,ih.2.1,?_,fun a ha =>
      (ih.2.2.2 a ha).trans (G.monotoneE hB (Set.Subset.refl _) a)⟩
    intro x hx
    apply le_trans _ (G.monotoneV hB (Set.Subset.refl _) x)
    by_cases h : x ∈ B
    · exact ih.2.2.1 x h
    apply (eligible x ⟨hx,h⟩).trans
    apply expect_le_expect
    intro i hi
    exact ind_mono (by simp only [witnessV,missing,G.mem_star.mp hi,h,false_or]; exact id)
  | @edges B R R' _ hR hs priority live eligible batch ih =>
    refine ⟨hs,?_,fun x hx => (ih.2.2.1 x hx).trans (G.monotoneV (Set.Subset.refl _) hR x),?_⟩
    · intro x
      by_cases h : x ∈ B
      · apply le_trans _ (ih.2.1 x)
        apply expect_le_expect
        intro i hi
        exact ind_mono fun hr => by
          by_contra hn
          exact (live i ⟨hr,hn⟩) (Or.inr (Or.inl ((G.mem_star.mp hi).symm ▸ h)))
      · apply le_trans _ (add_le_add (priority x h).le (batch x))
        unfold rate avg
        rw [← expect_add_distrib]
        apply expect_le_expect
        intro i _
        exact le_trans (ind_mono fun hr => by
          by_cases hh : G.edge i ∈ R
          · exact Or.inl (Or.inl hh)
          · exact Or.inr ⟨hr,hh⟩) (ind_or _ _)
    · intro a ha
      apply le_trans _ (G.monotoneE (Set.Subset.refl _) hR a)
      by_cases h : a ∈ R
      · exact ih.2.2.2 a h
      apply (eligible a ⟨ha,h⟩).trans
      apply expect_le_expect
      intro i hi
      exact ind_mono (G.live_witness i (live i (by rw [G.mem_cell.mp hi];exact ⟨ha,h⟩)))


/-- The bipartite link bound for nonnegative tests on original panels. -/
def Cross (γ : ℝ) : Prop :=
  ∀ v (f g : F → ℝ), (∀ i j, G.edge i = G.edge j → f i = f j) →
    (∀ i j, G.edge i = G.edge j → g i = g j) → (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
    G.avg v (fun i => f i * g (G.flip i)) ≤ 2 * (G.avg v f * G.avg v g) +
    (γ/2) * (G.avg v (fun i => (f i)^2) + G.avg v (fun i => (g i)^2))

end Corners
end LinearTest.Pruning
