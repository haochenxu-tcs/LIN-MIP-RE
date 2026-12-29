import Advance.PathTrim
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # The subsequence criterion for all retained cells simultaneously

In particular this applies to the ordinary subsequence extracted from a
readout. It does not assume that arbitrary ultrafilters are first countable. -/
namespace LinearTest.Path
open Filter
variable {l : Filter ℕ} [l.IsCountablyGenerated] {D : ℕ → Type}

theorem all_of_sequences {P Q : ∀ i, D i → Prop}
    (H : ∀ r : ℕ → ℕ, Tendsto r atTop l → ∀ x : ∀ n, D (r n),
      (∀ᶠ n in atTop, P (r n) (x n)) → ∀ᶠ n in atTop, Q (r n) (x n)) :
    ∀ᶠ i in l, ∀ x, P i x → Q i x := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨r,hr,hx⟩ := exists_seq_forall_of_frequently h
  push_neg at hx
  choose x hp hq using hx
  obtain ⟨n,hn⟩ := (H r hr x (Eventually.of_forall hp)).exists
  exact hq n hn

theorem all_pairs {P Q : ∀ i, D i → D i → Prop}
    (H : ∀ r : ℕ → ℕ, Tendsto r atTop l → ∀ x y : ∀ n, D (r n),
      (∀ᶠ n in atTop, P (r n) (x n) (y n)) → ∀ᶠ n in atTop, Q (r n) (x n) (y n)) :
    ∀ᶠ i in l, ∀ x y, P i x y → Q i x y := by
  have hs := all_of_sequences (l:=l) (D:=fun i => D i × D i) (P:=fun i z => P i z.1 z.2)
    (Q:=fun i z => Q i z.1 z.2) (fun r hr z => H r hr (fun n => (z n).1) (fun n => (z n).2))
  exact hs.mono fun i hi x y => hi (x,y)

theorem all_triples {P Q : ∀ i, D i → D i → D i → Prop}
    (H : ∀ r : ℕ → ℕ, Tendsto r atTop l → ∀ x y z : ∀ n, D (r n),
      (∀ᶠ n in atTop, P (r n) (x n) (y n) (z n)) → ∀ᶠ n in atTop,
        Q (r n) (x n) (y n) (z n)) :
    ∀ᶠ i in l, ∀ x y z, P i x y z → Q i x y z := by
  have hs := all_of_sequences (l:=l) (D:=fun i => D i × D i × D i)
    (P:=fun i z => P i z.1 z.2.1 z.2.2) (Q:=fun i z => Q i z.1 z.2.1 z.2.2)
    (fun r hr z => H r hr (fun n => (z n).1) (fun n => (z n).2.1) (fun n => (z n).2.2))
  exact hs.mono fun i hi x y z => hi (x,y,z)

end LinearTest.Path
