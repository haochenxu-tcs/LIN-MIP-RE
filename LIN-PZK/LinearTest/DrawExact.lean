import LinearTest.DrawAnchors
import LinearTest.DrawGenerators

/-! # Exact laws and exact completeness of the external block
All equations include the probabilities of rejection, with no
conditioning operation on the fair-tape distribution. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test Correction Words Atom
open scoped BigOperators Classical

variable {m : ℕ} {I G : Type} (ext : GroupAt m → I)
  (name : Gamma → I) (s : Bits 4 → Gamma) (g : GroupAt m)

theorem gamma_countable : Countable Gamma :=
  Function.Injective.countable (f := fun (x : Gamma) (i j : Fin 3) => x.val i j)
    (fun _ _ h => Subtype.ext h)

theorem block_raw (z : Bits (length m)) : ∃ w, block ext name s g z = .raw w := by
  let p (t : Test I) := ∃ w, t = .raw w
  have hr (h : GroupAt m) (x : Bits (9*m)) : p (right ext h x) := by
    unfold right
    cases draw x <;> exact ⟨_,rfl⟩
  refine mix_all (p := p) (mix_all (join_all ?_) (join_all (fun _ => hr _)))
    (mix_all (join_all (fun _ => hr _)) (fun _ => ⟨_,rfl⟩)) z
  intro x y
  unfold both
  cases draw x with
  | none => exact ⟨_,rfl⟩
  | some h => exact hr h y

theorem block_exact [Group G] (φ : GroupAt m →* G) (Y : I → G)
    (he : ∀ h, Y (ext h) = φ h) (ha : ∀ a ∈ Set.range s, Y (name a) = φ (reduction m a))
    (p : ℕ) [Fact p.Prime] (y : I) (z : Bits (length m)) :
    word (orient Y) (compile p y (block ext name s g z)) = 1 := by
  let ok (t : Test I) := word (orient Y) (compile p y t) = 1
  have hr (h : GroupAt m) (x : Bits (9*m)) : ok (right ext h x) := by
    unfold right
    cases draw x <;> simp [ok,compile,mulWord,word,orient,he]
  refine mix_all (p := ok) (mix_all (join_all ?_) (join_all (fun _ => hr _)))
    (mix_all (join_all (fun _ => hr _)) ?_) z
  · intro x y'
    unfold both
    cases draw x with
    | none => rfl
    | some h => exact hr h y'
  · intro x
    simp [ok,anchor,anchorWord,compile,word,orient,he,ha _ (Set.mem_range_self x)]

variable (hm : 0 < m) (f : W I → ℝ) (h0 : f [] = 0)
include hm h0

theorem right_exact (h : GroupAt m) :
    rawMean (right ext h) f = 21/64 * (𝔼 k, f (mulWord ext h k)) := by
  rw [← draw_law hm (fun k => f (mulWord ext h k))]
  apply expect_congr rfl
  intro z _
  unfold right
  cases draw z with
  | none => exact h0
  | some => rfl

theorem both_exact :
    rawMean (joinTests (both ext)) f = (21/64)^2 * (𝔼 h, 𝔼 k, f (mulWord ext h k)) := by
  rw [← pair_law hm (fun h k => f (mulWord ext h k)),join_mean]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  unfold both
  cases draw x with
  | none => exact h0
  | some h =>
    change rawValue f (right ext h y) = (draw y).elim 0 (fun k => f (mulWord ext h k))
    unfold right
    cases draw y with
    | none => exact h0
    | some => rfl

theorem powers_exact :
    rawMean (joinTests (powers ext g)) f =
      21/64 * (𝔼 x : Bits m, 𝔼 k, f (mulWord ext (g ^ (slot m x).val) k)) := by
  rw [mul_expect,join_mean]
  apply Fintype.expect_equiv ((Flat.bitsEquiv m).trans (slot m).symm)
  intro x
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact right_exact ext hm f h0 _

theorem fixed_exact :
    rawMean (joinTests (fixedGen ext s)) f =
      21/64 * (𝔼 x, 𝔼 k, f (mulWord ext (reduction m (s x)) k)) := by
  rw [mul_expect,join_mean]
  exact expect_congr rfl fun _ _ => right_exact ext hm f h0 _

theorem block_law :
    4 * rawMean (block ext name s g) f =
    (21/64)^2 * (𝔼 h, 𝔼 k, f (mulWord ext h k)) +
      21/64 * (𝔼 x : Bits m, 𝔼 k, f (mulWord ext (g ^ (slot m x).val) k)) +
      21/64 * (𝔼 x, 𝔼 k, f (mulWord ext (reduction m (s x)) k)) +
      (𝔼 x, f (anchorWord (name (s x)) (ext (reduction m (s x))))) := by
  unfold block
  rw [mix_mean,mix_mean,mix_mean,both_exact ext hm f h0,powers_exact ext g hm f h0,
    fixed_exact ext s hm f h0]
  have he : rawMean (anchor ext name s) f =
      𝔼 x, f (anchorWord (name (s x)) (ext (reduction m (s x)))) := rfl
  rw [he]
  ring

end LinearTest.Draw
