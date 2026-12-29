import Advance.AcrossMarks
import Advance.PathAll
import Advance.ExpandLabels

/-! # Simultaneous uniform repair on all retained components.
A finite certificate is pointwise in the cell. The tolerance is common to
the entire level, allowing the cell count and acting groups to grow. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass PanelRepair Expand
open scoped Classical Topology
set_option maxHeartbeats 250000

variable {J I : Type} [Fintype I]

structure Tile {X : Type} [Fintype X] {σ : I → Perm X} {δ : ℝ}
    (M : Marks J I X σ δ) (h ε : ℝ) where
  Z : Type
  fin : Fintype Z
  e : X ↪ Z
  Y : Set Z
  ne : Y.Nonempty
  act : Free M.A ↥Y
  τ : I → Perm ↥Y
  exact_comm : ∀ j a x, τ j (act.act a x) = act.act a (τ j x)
  expand : Expands τ (h/8)
  ratio : dist ((Fintype.card Z : ℝ) / Fintype.card X) 1 ≤ ε
  cover : dist (density Y) 1 ≤ ε
  full : density (Set.range e)ᶜ ≤ ε
  kept : density (Set.range (Function.Embedding.subtype (· ∈ Y)))ᶜ ≤ ε
  edit : ∀ j, density {x : X |
    ¬∃ hx : e x ∈ Y, (τ j ⟨e x,hx⟩).val = e (σ j x)} ≤ ε
  marks : ∀ a : M.A, density {x : X |
    ¬∃ hx : e x ∈ Y, (act.act a ⟨e x,hx⟩).val = e (M.V a x)} ≤ ε

attribute [instance] Tile.fin

namespace Tile
variable {X : ℕ → Type} [∀ i, Fintype (X i)]
    {δ : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    (M : ∀ i, Marks J I (X i) (σ i) (δ i)) {h : ℝ}

theorem eventually [∀ i, Nonempty (X i)] (hh : 0 < h) (he : ∀ i, Expands (σ i) h)
    (hd : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Nonempty (Tile (M n) h ε) := by
  obtain ⟨k,⟨R⟩⟩ := ready M hh he hd
  have hx : ∀ᶠ n in atTop, ∀ j, density {x : X (n+k) |
      ¬∃ hx : R.e n x ∈ R.Y n, (R.τ n j ⟨R.e n x,hx⟩).val =
        R.e n (σ (n+k) j x)} < ε :=
    eventually_all.mpr fun j => (R.edit j).eventually_lt_const hε
  have hm : ∀ᶠ n in atTop, ∀ a : (M (n+k)).A, density {x : X (n+k) |
      ¬∃ hx : R.e n x ∈ R.Y n, ((R.act n).act a ⟨R.e n x,hx⟩).val =
        R.e n ((M (n+k)).V a x)} < ε :=
    diagonal fun a => (R.marks a).eventually_lt_const hε
  have hf : Tendsto (fun n => density (Set.range (R.e n))ᶜ) atTop (𝓝 0) := R.fullRange
  have hg : Tendsto (fun n => density (Set.range (R.z n))ᶜ) atTop (𝓝 0) := R.subRange
  have hs : ∀ᶠ n in atTop, Nonempty (Tile (M (n+k)) h ε) := by
    filter_upwards [hx,hm,hf.eventually_lt_const hε,hg.eventually_lt_const hε,
      Metric.tendsto_nhds.mp R.ratio ε hε,Metric.tendsto_nhds.mp R.cover ε hε]
      with n hx hm hf hg hr hc
    exact ⟨⟨R.Z n,R.fin n,R.e n,R.Y n,R.ne n,R.act n,R.τ n,R.exact_comm n,
      R.expand n,hr.le,hc.le,hf.le,hg.le,fun j => (hx j).le,fun a => (hm a).le⟩⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop (n+k)] with m hm
  exact (congrArg (fun i => Nonempty (Tile (M i) h ε)) (Nat.sub_add_cancel (show k ≤ m by omega))).mp
    (hn (m-k) (by omega))

def trail {ε : ℕ → ℝ} (R : ∀ i, Tile (M i) h (ε i)) (ht : Tendsto ε atTop (𝓝 0)) :
    Ready M h 0 where
  Z n := (R n).Z
  fin n := (R n).fin
  e n := (R n).e
  Y n := (R n).Y
  ne n := (R n).ne
  act n := (R n).act
  τ n := (R n).τ
  exact_comm n := (R n).exact_comm
  expand n := (R n).expand
  ratio := Metric.tendsto_nhds.mpr fun _ hb =>
    (ht.eventually_lt_const hb).mono fun n hn => lt_of_le_of_lt (R n).ratio hn
  cover := Metric.tendsto_nhds.mpr fun _ hb =>
    (ht.eventually_lt_const hb).mono fun n hn => lt_of_le_of_lt (R n).cover hn
  edit j := squeeze_zero (fun _ => density_nonneg _) (fun n => (R n).edit j) ht
  marks a := squeeze_zero (fun _ => density_nonneg _) (fun n => (R n).marks (a n)) ht

end Tile

theorem simultaneous_tiles {l : Filter ℕ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    {C : ℕ → Type} {X : ∀ i, C i → Type}
    [∀ i c, Fintype (X i c)] [∀ i c, Nonempty (X i c)]
    {δ : ℕ → ℝ} {σ : ∀ i c, I → Perm (X i c)} {h : ℝ}
    (M : ∀ i c, Marks J I (X i c) (σ i c) (δ i))
    (hh : 0 < h) (he : ∀ i c, Expands (σ i c) h) (hd : Tendsto δ l (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ c, Nonempty (Tile (M i c) h (ε i)) := by
  apply slow_eventually hl (fun i e => ∀ c, Nonempty (Tile (M i c) h e))
  intro ε hε
  have hu := all_of_sequences (l:=l) (D:=C) (P:=fun _ _ => True)
    (Q:=fun i c => Nonempty (Tile (M i c) h ε)) fun r hr c _ =>
      Tile.eventually (fun n => M (r n) (c n)) hh (fun n => he _ _) (hd.comp hr) hε
  exact hu.mono fun i hi c => hi c trivial

end LinearTest.Path
