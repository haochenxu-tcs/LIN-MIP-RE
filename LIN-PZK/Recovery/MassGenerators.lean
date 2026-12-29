import Recovery.MassEdits
import Recovery.MassTheorem

/-!
# The padded expander application with original generator estimates

The raw panel permutations are given in their own labelled copies.
Their comparison with the unpadded generators and the comparison of
the two gluings with the identity are the only edits charged. The list
representing each base expansion generator is fixed across n.
-/
noncomputable section
namespace LinearTest.Pruning.PanelEdits
variable {Z : ℕ → Type} {K : Type} (R : ∀ n, K → Equiv.Perm (Z n))

theorem panel_words {F V E : Type} {G : Corners F V E} (n : ℕ) (C : G.Copies (Z n))
    (hc : ∀ k, C.PanelMove (R n k)) (w : List K) :
    C.PanelWord w.length (evaluate R w n) := by
  refine ⟨w.map (R n),?_,rfl,(List.length_map _).le⟩
  intro U hU
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hU
  exact hc k

end LinearTest.Pruning.PanelEdits

namespace LinearTest.Repair
open Flags Pruning Pruning.PanelEdits Filter ExpanderMass
open scoped Classical Topology

variable {m p : ℕ} [Fact p.Prime] {δ η : ℝ}
    (A : ℕ → Source p) (L : ℕ → Type) [∀ n, Fintype (A n).E] [∀ n, Group (L n)]
    [∀ n, Fintype (L n)] [∀ n, MulAction (L n) (A n).F] [∀ n, MulAction (L n) (A n).V]
    [∀ n, MulAction (L n) (A n).E]
    {Z : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    (C : ∀ n, (A n).H.Copies (Z n))
    {Y : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {Q : Type} [Fintype Q] [Nonempty Q] {I K : Type} [Fintype I]

theorem punctured_from_generators (hp : Sufficient m p δ η)
    (G : ∀ n, (A n).Assembly m) (H : ∀ n, (A n).Transports (L n))
    (hmask : Tendsto (fun n => (A n).H.error) atTop (𝓝 0))
    (e : ∀ n, Y n × Q ↪ Z n)
    (hpad : Tendsto (fun n => density (Set.range (e n))ᶜ) atTop (𝓝 0))
    (hg : ∀ j, Close e (fun n => (C n).label j) 1)
    (j : K → Fin 3) (b : K → Bool) (R : ∀ n, K → Equiv.Perm (Z n))
    (hr : ∀ n k z, (A n).H.edge ((C n).index (R n k z,j k,b k)) =
      (A n).H.edge ((C n).index (z,j k,b k)))
    (S : ∀ n, K → Equiv.Perm (Y n × Q))
    (hed : ∀ k, Close e (fun n => R n k) (fun n => S n k))
    (σ : ∀ n, I → Equiv.Perm (Y n))
    {h : ℝ} (hc : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → Y n → Equiv.Perm Q)
    (w : I → List K)
    (hw : ∀ i, Tendsto (fun n => density
      {p : Y n × Q | evaluate S (w i) n p ≠ (σ n i p.1, τ n i p.1 p.2)}) atTop (𝓝 0)) :
    ChamberConclusion A L m (Fintype.card Q) δ η := by
  let T := fun n k => (C n).move (j k) (R n k)
  have ht (k : K) : Close e (fun n => T n k) (fun n => S n k) :=
    (hed k).transport (hg (j k))
  have hm (n : ℕ) (k : K) : (C n).PanelMove (T n k) := ⟨j k,b k,R n k,rfl,hr n k⟩
  apply punctured_from_padded A L C (fun n i => evaluate T (w i) n) hp G H hmask
    (fun i => ⟨(w i).length,fun n => panel_words T n (C n) (hm n) (w i)⟩) e hpad σ hc hexp τ
  exact fun i => (close_words T S ht (w i)).edit (fun n x => (σ n i x.1, τ n i x.1 x.2)) (hw i)

end LinearTest.Repair
