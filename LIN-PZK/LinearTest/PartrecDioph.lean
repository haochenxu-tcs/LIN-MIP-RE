import LinearTest.PartrecCore
import LinearTest.DiophBound

/-!
# Graphs of partial recursive functions via bounded quantification

The primitive-recursion witness includes its initial and terminal values,
so the coding covers zero steps. Unbounded search requires a defined nonzero
value at every preceding index. Thus divergence at an earlier index cannot
be bypassed by supplying a later zero.
-/

namespace LinearTest.DPRM
open Dioph Finset

variable {f g : ℕ →. ℕ}

private def iteratePart (f g : ℕ →. ℕ) (a n : ℕ) : Part ℕ :=
  Nat.rec (f a) (fun i ih => ih.bind fun z => g (Nat.pair a (Nat.pair i z))) n

private theorem run_iff (a n y : ℕ) :
    y ∈ iteratePart f g a n ↔ ∃ t : ℕ → ℕ, t 0 ∈ f a ∧ t n = y ∧
      ∀ i < n, t (i+1) ∈ g (Nat.pair a (Nat.pair i (t i))) := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => y, h, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · rintro ⟨t, ht, rfl, _⟩
      exact ht
  | succ n ih =>
    change y ∈ (iteratePart f g a n).bind (fun z => g (Nat.pair a (Nat.pair n z))) ↔ _
    rw [Part.mem_bind_iff]
    constructor
    · rintro ⟨z, hz, hy⟩
      obtain ⟨t, ht, hn, hs⟩ := (ih z).mp hz
      let u := fun i => if i ≤ n then t i else y
      refine ⟨u, by simpa only [u, Nat.zero_le, if_true] using ht, by simp [u], ?_⟩
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hlt
      · simpa [u, hn] using hy
      · simpa only [u, if_pos (Nat.succ_le_of_lt hlt), if_pos hlt.le] using hs i hlt
    · rintro ⟨t, ht, rfl, hs⟩
      exact ⟨t n, (ih _).mpr ⟨t, ht, rfl, fun i hi => hs i (Nat.lt_succ_of_lt hi)⟩,
        hs n (Nat.lt_succ_self n)⟩

private theorem packed_iff (a n y : ℕ) :
    y ∈ iteratePart f g a n ↔ ∃ b c : ℕ,
      digit b c 0 ∈ f a ∧ digit b c n = y ∧
      ∀ i < n, digit b c (i+1) ∈ g (Nat.pair a (Nat.pair i (digit b c i))) := by
  rw [run_iff]
  constructor
  · rintro ⟨t, ht, hn, hs⟩
    let b := (range (n+1)).sup t + 2
    have hb : 1 < b := by unfold b; omega
    have hlt (i : ℕ) (hi : i < n+1) : t i < b := by
      have h : t i ≤ (range (n+1)).sup t := le_sup (mem_range.mpr hi)
      unfold b
      omega
    let c := pack (n+1) b t
    have he (i : ℕ) (hi : i ≤ n) : digit b c i = t i :=
      digit_pack hb hlt (Nat.lt_succ_of_le hi)
    refine ⟨b, c, by rwa [he 0 (Nat.zero_le _)], by rwa [he n le_rfl], ?_⟩
    intro i hi
    rw [he _ hi, he _ hi.le]
    exact hs i hi
  · rintro ⟨b, c, h⟩
    exact ⟨digit b c, h⟩

private theorem digit_fn {α : Type} {b c i : (α → ℕ) → ℕ}
    (hb : DiophFn b) (hc : DiophFn c) (hi : DiophFn i) :
    DiophFn (fun v => digit (b v) (c v) (i v)) :=
  mod_dioph (div_dioph hc (pow_dioph hb hi)) hb

private theorem run_dioph (h : BoundedAll) (hf : Graph f) (hg : Graph g)
    {α : Type} [Fintype α] {a n y : (α → ℕ) → ℕ}
    (ha : DiophFn a) (hn : DiophFn n) (hy : DiophFn y) :
    Dioph (fun v => y v ∈ iteratePart f g (a v) (n v)) := by
  have hw : Dioph (fun v => ∃ b c : ℕ, digit b c 0 ∈ f (a v) ∧ digit b c (n v) = y v ∧
      ∀ i < n v, digit b c (i+1) ∈ g (Nat.pair (a v) (Nat.pair i (digit b c i)))) := by
    apply exists_dioph
    apply exists_dioph
    have ha' := reindex_diophFn some (reindex_diophFn some ha)
    have hn' := reindex_diophFn some (reindex_diophFn some hn)
    have hy' := reindex_diophFn some (reindex_diophFn some hy)
    have hb := proj_dioph (some none : Option (Option α))
    have hc := proj_dioph (none : Option (Option α))
    refine Dioph.inter (hf ha' (digit_fn hb hc (const_dioph 0)))
      (Dioph.inter (eq_dioph (digit_fn hb hc hn') hy') ?_)
    apply h _ _ hn'
    have hi := proj_dioph (none : Option (Option (Option α)))
    have hb' := reindex_diophFn some hb
    have hc' := reindex_diophFn some hc
    exact hg (pair_dioph (reindex_diophFn some ha')
      (pair_dioph hi (digit_fn hb' hc' hi))) (digit_fn hb' hc' (add_dioph hi (const_dioph 1)))
  exact Dioph.ext hw fun _ => (packed_iff _ _ _).symm

private theorem search_iff (f : ℕ →. ℕ) (a y : ℕ) :
    y ∈ Nat.rfind (fun i => (fun z => decide (z = 0)) <$> f (Nat.pair a i)) ↔
      0 ∈ f (Nat.pair a y) ∧ ∀ i < y, ∃ z, z ∈ f (Nat.pair a i) ∧ z ≠ 0 := by
  simp [Nat.mem_rfind, Part.mem_map_iff]

private theorem search_dioph (h : BoundedAll) (hf : Graph f) :
    Graph (fun a => Nat.rfind fun i => (fun z => decide (z = 0)) <$> f (Nat.pair a i)) := by
  intro α _ a y ha hy
  have hp : Dioph (fun v => ∀ i < y v, ∃ z, z ∈ f (Nat.pair (a v) i) ∧ z ≠ 0) := by
    apply h _ _ hy
    apply exists_dioph
    have hi := proj_dioph (some none : Option (Option α))
    have hz := proj_dioph (none : Option (Option α))
    exact Dioph.inter (hf (pair_dioph (reindex_diophFn some (reindex_diophFn some ha)) hi) hz)
      (ne_dioph hz (const_dioph 0))
  exact Dioph.ext (Dioph.inter (hf (pair_dioph ha hy) (const_dioph 0)) hp)
    fun _ => (search_iff _ _ _).symm

theorem graph_of_partrec (h : BoundedAll) (hf : Nat.Partrec f) : Graph f := by
  induction hf with
  | zero =>
    intro α _ x y _ hy
    exact Dioph.ext (eq_dioph hy (const_dioph 0)) fun _ => Part.mem_some_iff.symm
  | succ =>
    intro α _ x y hx hy
    exact Dioph.ext (eq_dioph hy (add_dioph hx (const_dioph 1))) fun _ => Part.mem_some_iff.symm
  | left =>
    intro α _ x y hx hy
    exact Dioph.ext (eq_dioph hy (left_dioph hx)) fun _ => Part.mem_some_iff.symm
  | right =>
    intro α _ x y hx hy
    exact Dioph.ext (eq_dioph hy (right_dioph hx)) fun _ => Part.mem_some_iff.symm
  | pair _ _ ih jh => exact ih.pair jh
  | comp _ _ ih jh => exact ih.comp jh
  | prec _ _ ih jh =>
    intro α _ x y hx hy
    exact run_dioph h ih jh (left_dioph hx) (right_dioph hx) hy
  | rfind _ ih => exact search_dioph h ih

/-- Substitution form of the partial recursive graph theorem. -/
theorem partrec_dioph (h : BoundedAll) {f : ℕ →. ℕ} (hf : Nat.Partrec f)
    {α : Type} [Fintype α] {x y : (α → ℕ) → ℕ} (hx : DiophFn x) (hy : DiophFn y) :
    Dioph (fun v => y v ∈ f (x v)) :=
  graph_of_partrec h hf hx hy

end LinearTest.DPRM
