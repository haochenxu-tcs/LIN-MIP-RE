import Advance.AcrossBatch

/-! # A single ambient enlargement and a single family of free actions
simultaneously realize every fixed word on all of its matched pairs. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom ChartsRecovery
open scoped Classical Topology
set_option maxHeartbeats 260000

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto r atTop l)

abbrev Extended (i : ℕ) := Store.Space (T.S (r i)) (R i)
abbrev embed (i : ℕ) (A : (T.S (r i)).Cell) := Store.incl (T.S (r i)) (R i) A
abbrev step (w : W D) (i : ℕ) := Store.move (T.S (r i)) (R i) (execute U w (r i))

abbrev discrepancy (w : W D) (i : ℕ) (A B : (T.S (r i)).Cell)
    (x : twoCenter (N.G.L (r i) A).H) (y : twoCenter (N.G.L (r i) B).H) :=
  metric (N.embed hG z R i A) (N.embed hG z R i B) (N.step hG z R w i)
    ((R i A).act.perm x) ((R i B).act.perm y)

include ht hr

theorem global_error (w : W D) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in atTop, ∀ A B, (T.S (r i)).Chain (U (r i)) (δ (r i)) w A B →
      ∃ φ : twoCenter (N.G.L (r i) A).H ≃* twoCenter (N.G.L (r i) B).H,
        (∀ x, (φ x).val = N.arrow (r i) w A B x.val) ∧
        ∀ x, N.discrepancy hG z R w i A B x (φ x) < b := by
  apply all_pairs
  intro f hf A B hp
  let s := r ∘ f
  let R' : N.Sheet hG z s (ε ∘ f) := fun i => R (f i)
  have hm := N.transported (hr.comp hf) hp
  let θ := N.move s w A B
  have existsψ (i : ℕ) : ∃ ψ : twoCenter (N.fiber s A i).H → twoCenter (N.fiber s B i).H,
      IsIso (θ i) → ∀ x, (ψ x).val = θ i x.val := by
    by_cases hi : IsIso (θ i)
    · obtain ⟨φ,hφ⟩ := hi.restrict
      exact ⟨φ,fun _ => hφ⟩
    · exact ⟨fun _ => 1,fun h => (hi h).elim⟩
  choose ψ hψ using existsψ
  have ha : ∀ᶠ i in atTop, ∀ x, N.discrepancy hG z R' w i (A i) (B i) x (ψ i x) < b := by
    apply diagonal
    intro x
    have hs := hm.forward (fun i => (x i).val)
    have he : Square (incl T s A) (incl T s B) (along (execute U w) s)
        (fun i => (N.fiber s A i).u (x i).val)
        (fun i => (N.fiber s B i).u (ψ i (x i)).val) := by
      refine hs.congr (fixed_close _) (Close.eventual ?_)
      filter_upwards [hm.iso] with i hi
      exact congrArg (N.fiber s B i).u (hψ i hi (x i)).symm
    have hh := he.ready_marks (U':=N.step hG z R' w)
      (N.trail hG z R' A (ht.comp hf)) (N.trail hG z R' B (ht.comp hf))
      (N.layout hG z R' A B) (fun _ _ => rfl) x (fun i => ψ i (x i))
    exact hh.comm.eventually_lt_const hb
  filter_upwards [hm.iso,ha] with i hi ha
  obtain ⟨φ,hφ⟩ := hi.restrict
  refine ⟨φ,hφ,fun x => ?_⟩
  have hxy : φ x = ψ i x := Subtype.ext ((hφ x).trans (hψ i hi x).symm)
  exact (congrArg (fun y => N.discrepancy hG z R' w i (A i) (B i) x y < b) hxy.symm).mp (ha x)

end LinearTest.Path.Network
