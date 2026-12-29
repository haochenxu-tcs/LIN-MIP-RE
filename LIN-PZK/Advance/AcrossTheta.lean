import Advance.PathCharacteristic
import Advance.AcrossJumpLimit

/-! # Uniform partial transport along the actual canonical center maps. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass Expand Hon.FiniteImage Test Atom ChartsRecovery
open scoped Classical Topology
set_option maxHeartbeats 185000

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) {r : ℕ → ℕ}
    {A B : ∀ n, (T.S (r n)).Cell} {w : W D}
    (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n))

abbrev transportError (i : ℕ) (w : W D) (A B : (T.S i).Cell)
    (x : twoCenter (N.G.L i A).H) :=
  let j := jump (Function.Embedding.subtype (· ∈ A.val))
    (Function.Embedding.subtype (· ∈ B.val)) (execute U w i)
  density {t | (N.G.L i B).u (N.theta i w A B x).val (j t) ≠ j ((N.G.L i A).u x.val t)}

theorem jump_le (i : ℕ) (w : W D) (A B : (T.S i).Cell)
    (x : twoCenter (N.G.L i A).H) :
    N.transportError i w A B x ≤ N.thetaError i w A B x :=
  jump_metric (Function.Embedding.subtype (· ∈ A.val)) (Function.Embedding.subtype (· ∈ B.val))
    (execute U w i) ((N.G.L i A).u x.val) ((N.G.L i B).u (N.theta i w A B x).val)

theorem all_jumps [l.IsCountablyGenerated] (w : W D) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      ∀ x, N.transportError i w A B x < b :=
  (N.theta_small w hb).mono fun i hi A B hm x => lt_of_le_of_lt (N.jump_le i w A B x) (hi A B hm x)

include hr hp

theorem center_square (x : ∀ n, twoCenter (N.fiber r A n).H) :
    Square (incl T r A) (incl T r B) (along (execute U w) r)
      (fun n => (N.fiber r A n).u (x n).val)
      (fun n => (N.fiber r B n).u (N.theta (r n) w (A n) (B n) (x n)).val) := by
  have hm := N.transported hr hp
  refine (hm.forward (fun n => (x n).val)).congr (fixed_close _) (Close.eventual ?_)
  filter_upwards [hm.iso] with i hi
  exact congrArg (N.fiber r B i).u (hi.val (x i)).symm

theorem jump_limit (x : ∀ n, twoCenter (N.fiber r A n).H) :
    Tendsto (fun n => N.transportError (r n) w (A n) (B n) (x n)) atTop (𝓝 0) :=
  (N.center_square hr hp x).jump_metric

theorem jump_uniform {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ x, N.transportError (r n) w (A n) (B n) x < b :=
  diagonal fun x => (N.jump_limit hr hp x).eventually_lt_const hb

end LinearTest.Path.Network
