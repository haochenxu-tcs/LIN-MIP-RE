import LinearTest.DecompCoverage

/-! # Rank selection on the completed patches
No point-law or rank-weight hypothesis is required. Both are determined
by the sizes of the positive-signal components. For the profile comparison
one can minimize separately over maps in each direction for each pair.
This does not assert that such maps preserve group multiplication.
-/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv Parity Finset
open scoped BigOperators Classical

namespace Padding
variable {X Ω B K J : Type} [CommGroup B] [Fintype B] {p : ℕ} [Fact p.Prime]
    (D : X → Patch Ω B p) (h : ∀ x, 0 < (D x).size)

include h in
theorem best_map (x y : X) :
    ∃ j : Fin (D x).size → Fin (D y).size,
      ∀ k, edgeError (D x) (D y) j ≤ edgeError (D x) (D y) k := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (edgeError (D x) (D y))
    ⟨fun _ => ⟨0,h y⟩,mem_univ _⟩
  exact ⟨j,fun k => hj _ (mem_univ k)⟩

def best (h : ∀ x, 0 < (D x).size) : Links D :=
  fun x y => (best_map D h x y).choose

theorem best_le (x y : X) (k : Fin (D x).size → Fin (D y).size) :
    edgeError (D x) (D y) (best D h x y) ≤ edgeError (D x) (D y) k :=
  (best_map D h x y).choose_spec k

theorem path_min (Y : K → Perm X) (q : Probe K J) (x : X)
    (f : ∀ i, Fin (D x).size → Fin (D (target Y q x i)).size)
    (g : ∀ i, Fin (D (target Y q x i)).size → Fin (D x).size) :
    pathError D Y (best D h) q x ≤
      ∑ i, let y := target Y q x i
           edgeError (D x) (D y) (f i) + edgeError (D y) (D x) (g i) :=
  sum_le_sum fun i _ => add_le_add (best_le D h _ _ (f i)) (best_le D h _ _ (g i))

end Padding

namespace ExternalPorts
open Padding

variable {I M K J H E A R T : Type} [Fintype I] [Fintype A] [DecidableEq A]
    [Fintype R] [Nonempty R] [Fintype T]
    {r : A → ℕ} {p : ℕ} [Fact p.Prime]
    {C : I → Type} [∀ i, Fintype (C i)]
    (V : ∀ i, C i → Type) [∀ i c, Fintype (V i c)] [∀ i c, Nonempty (V i c)]
    (L : I → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    [∀ i, Nonempty (Chart V L i)] [Nonempty (Vertex V)]
    {Z : Type} [Fintype Z] [Nonempty Z]
    {B : I → Type} [∀ i, CommGroup (B i)] [∀ i, Fintype (B i)]
    (n : ℕ) (e : Vertex V ↪ Atom.Pt r)
    (D : ∀ i, Chart V L i → Patch (Atom.Pt r) (B i) p)
    (P : ∀ i x, Padding (V i x.1.1) Z (D i x).size)
    (Y : ∀ i, K → Perm (Chart V L i)) (label : ∀ i, J × H → Chart V L i → B i)
    (S : Name M J E → Perm (Atom.Pt r)) (f : A → ZMod p)
    (u : Test.W (Name M J E) → Bool)
    (Q : R → Access M K J H) (v : T → Test (Name M J E))
    {δ a c : ℝ}

set_option maxHeartbeats 600000 in
theorem ranked_padded (ha : 0 < a)
    (hs : a * Fintype.card (Atom.Pt r) ≤ (Fintype.card (Vertex V) : ℝ))
    (hB : ∀ i, ∀ z : B i, z*z=1) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hrel : ∀ i x, δ * (D i x).size ≤ (D i x).d)
    (hC : ∀ i x, Invariant (pull _ (D i x).τ) (D i x).code)
    (hmin : ∀ i x, Minimum (D i x).code (D i x).d)
    (hg : ∀ i x, (D i x).g ∈ (D i x).code) (hne : ∀ i x, (D i x).g ≠ 0)
    (hk : ∀ z, (Q z).native.k ≤ n)
    (hdom : Dominates p (fun z => (Q z).native) v c) (extra : I → ℝ) :
    ∃ i, 0 < mass V i ∧ Nonempty (Chart V L i) ∧
      δ * (𝔼 z, 𝔼 x, reject (Y i) (table n (D i) (label i)) (chart (Q z)) x) +
        2^n * extra i ≤
      2^n * (4 / a * (c * (𝔼 t, Test.pointLoss u S f (v t))) +
        ∑ j, mass V j * rankCost (linked V L e D P) Y label S f Q δ
          (fun k => best (D k) (fun x => (P k x).positive)) extra j) := by
  exact ranked n (mass V) (linked V L e D P) Y label S f u Q v
    (mass_nn V) (mass_total V) hB h2 hd hd' (by positivity : 0 ≤ 4/a)
    (coverage V L e D P ha hs) (fun i x => (P i x).positive) hrel hC hmin hg hne
    hk hdom (fun k => best (D k) (fun x => (P k x).positive)) extra

end ExternalPorts
end LinearTest.BitGame
