import Advance.TransBack
import Advance.PathBack
/-! # Rank-averaged frame transport on an arbitrary fixed relator.
The estimate is uniform in both the copy numbering and the frames. -/
noncomputable section
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 4096
namespace LinearTest.Path.Network
open Filter Equiv Expand Stage Regroup Test Atom ChartsRecovery Framing ExpanderMass Finset
open Words (word)
open scoped Classical BigOperators Topology

variable {Γ I D K : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) [l.IsCountablyGenerated]

private theorem read_of_fixed {Q : Type} (ι : K → D) (w : W K)
    (Y : D → Perm Q) (x : Q) (hx : word (orient Y) (rename ι w) x = x) :
    read (Y ∘ ι) w x = x := by
  rw [rename_eval] at hx
  let v := word (orient (Y ∘ ι)) w
  change v x = x at hx
  change v⁻¹ x = x
  exact (congrArg (fun y => v⁻¹ y) hx).symm.trans (Perm.inv_apply_self v x)

theorem broken_local (ι : K → D) (w : W K) (he : Tower.Returns l U (rename ι w)) :
    ∀ᶠ i in l, ∀ {Q B : Type} [Fintype Q] [CommGroup B] (Y : D → Perm Q)
      (c : Q → (T.S i).Cell) (e : ∀ x, N.basis i (c x) B),
      density {x | broken (Y ∘ ι) (N.connect i ι (Y ∘ ι) c e) w x} ≤
      density {x | ¬Trace (T.S i) (U i) (δ i) ι (Y ∘ ι) c w x} +
        Hamming.d (word (orient Y) (rename ι w)) 1 := by
  filter_upwards [N.back_path ι w,N.twist_returns he] with i h₁ h₂
  intro Q B _ _ Y c e
  refine density_union_bound ?_
  intro x hx
  by_contra hn
  have ht : Trace (T.S i) (U i) (δ i) ι (Y ∘ ι) c w x :=
    not_not.mp (fun h => hn (Or.inl h))
  have hf : word (orient Y) (rename ι w) x = x :=
    not_not.mp (fun h => hn (Or.inr h))
  have hr := read_of_fixed ι w Y x hf
  have hb := h₁ (Y ∘ ι) c e x ht
  have hc := ht.chain
  rw [hr] at hb hc
  exact (hx.resolve_left (not_not.mpr hr)) (hb.trans ((h₂ _ _ hc).2 (e x)))

theorem broken_bound (ι : K → D) (w : W K) (he : Tower.Returns l U (rename ι w)) :
    ∀ᶠ i in l, ∀ {R : Type} [DecidableEq R] {p : ℕ} (f : X i → ZMod p) (α : ℝ)
      (r : Cut.Signal (T.S i) f α → R)
      (π : ∀ j, D → Perm (Cut.Copies (T.S i) f α r j))
      {B : Ranks r → Type} [∀ j, CommGroup (B j)]
      (e : ∀ j (x : Cut.Copies (T.S i) f α r j), N.basis i x.1.val.val (B j)),
      (∑ j, weight r (Cut.signalSize (T.S i) f α) j *
        density {x | broken (π j ∘ ι)
          (N.connect i ι (π j ∘ ι) (fun y => y.1.val.val) (e j)) w x}) ≤
      Cut.traceCost (T.S i) f α r (U i) (δ i) π ι w +
      ∑ j, weight r (Cut.signalSize (T.S i) f α) j *
        Hamming.d (word (orient (π j)) (rename ι w)) 1 := by
  filter_upwards [N.broken_local ι w he] with i hi
  intro R _ p f α r π B _ e
  unfold Cut.traceCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hi (π j) (fun y => y.1.val.val) (e j)) (weight_nonneg ..)

end LinearTest.Path.Network
