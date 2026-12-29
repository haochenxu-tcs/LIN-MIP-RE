import LinearTest.TraceGates
import LinearTest.DiophCircuit

/-! # Single existential certificate for a bounded family of Diophantine witnesses -/
namespace LinearTest.DPRM
open Finset

variable {α β : Type}

abbrev Wire (α β : Type) := Option α ⊕ β

def Table (gs : List (Gate (Wire α β))) (v : α → ℕ) (n k : ℕ)
    (w : Wire α β → ℕ) : Prop :=
  n ≤ 2^k ∧
  (base k - 1) * w (.inl none) + base k * ones n (base k) = n * base k ^ n ∧
  (∀ a, Column n k w (.inl (some a)) (v a)) ∧
  (∀ a, Window n k (w a)) ∧
  ∀ g ∈ gs, Gate.Packed n k w g

def input (v : α → ℕ) (i : ℕ) (j : Option α) := j.elim i v

theorem table_read {gs : List (Gate (Wire α β))} {v : α → ℕ} {n k : ℕ} {w : Wire α β → ℕ}
    (h : Table gs v n k w) (i : ℕ) (hi : i < n) :
    ∃ y : β → ℕ, ∀ g ∈ gs, g.Holds (Sum.elim (input v i) y) := by
  obtain ⟨hn,hc,hv,hw,hg⟩ := h
  have ht := trace_base k
  have hprog : w (.inl none) = pack n (base k) id := by
    exact Nat.eq_of_mul_eq_mul_left (show 0 < base k - 1 by omega)
      (Nat.add_right_cancel (hc.trans (pack_id_eq n _ ht).symm))
  let y := fun a => unpack k w i (.inr a)
  have he : Sum.elim (input v i) y = unpack k w i := by
    funext j
    rcases j with (_|a)|b
    · change i = digit (base k) (w (.inl none)) i
      rw [hprog]
      exact (digit_pack (x := id) ht (fun j hj => (hj.trans_le hn).trans (trace_lt k)) hi).symm
    · exact (Column.read (hv a) hi).symm
    · rfl
  refine ⟨y,fun g hmem => ?_⟩
  rw [he]
  exact Gate.read hw (hg g hmem) i hi

theorem common_width {ι : Type} [Fintype ι] [Fintype α]
    (gs : List (Gate ι)) (v : α → ℕ) (n : ℕ) (x : ℕ → ι → ℕ) :
    ∃ k : ℕ, n ≤ 2^k ∧ (∀ a, v a < 2^k) ∧ (∀ i < n, ∀ a, x i a < 2^k) ∧
      ∀ g ∈ gs, g.literal < 2^k := by
  classical
  let t := (gs.toFinset.image Gate.literal) ∪ (univ.image v) ∪
    ((range n ×ˢ univ).image (fun z => x z.1 z.2))
  let k := n + t.sup id
  have hp : k < 2^k := Nat.lt_two_pow_self
  have h (a : ℕ) (ha : a ∈ t) : a < 2^k := by
    have hu : a ≤ t.sup id := le_sup (f := id) ha
    exact lt_of_le_of_lt (hu.trans (Nat.le_add_left ..)) hp
  refine ⟨k, (Nat.le_add_right ..).trans hp.le, fun a => h _ ?_,
    fun i hi a => h _ ?_,fun g hg => h _ ?_⟩
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem v (mem_univ _)))
  · exact mem_union_right _ (mem_image.mpr ⟨(i,a),mem_product.mpr ⟨mem_range.mpr hi,mem_univ a⟩,rfl⟩)
  · exact mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ (List.mem_toFinset.mpr hg)))

theorem table_write [Fintype α] [Fintype β] {gs : List (Gate (Wire α β))}
    {v : α → ℕ} {n : ℕ} (h : ∀ i < n, ∃ y : β → ℕ,
      ∀ g ∈ gs, Gate.Holds (Sum.elim (input v i) y) g) :
    ∃ k w, Table gs v n k w := by
  classical
  have H (i : ℕ) : ∃ y : β → ℕ, i < n →
      ∀ g ∈ gs, Gate.Holds (Sum.elim (input v i) y) g := by
    by_cases hi : i < n
    · obtain ⟨a,ha⟩ := h i hi
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose y hy using H
  let x := fun i => Sum.elim (input v i) (y i)
  obtain ⟨k,hn,hv,hx,hl⟩ := common_width gs v n x
  refine ⟨k,columns n k x,hn,pack_id_eq n _ (trace_base k),fun a => ?_,fun a => ?_,
    fun g hg => Gate.write hx (hl g hg) (fun i hi => hy i hi g hg)⟩
  · exact ⟨hv a,pack_const n (base k) (v a)⟩
  · exact trace_window (x := fun i => x i a) (fun i hi => hx i hi a)

theorem tables_iff [Fintype α] [Fintype β] {P : (α → ℕ) → ℕ → Prop}
    (gs : List (Gate (Wire α β))) (hc : ∀ z : Option α → ℕ, P (z ∘ some) (z none) ↔
        ∃ y, ∀ g ∈ gs, Gate.Holds (Sum.elim z y) g) (v : α → ℕ) (n : ℕ) :
    (∀ i < n, P v i) ↔ ∃ k w, Table gs v n k w := by
  constructor
  · exact fun h => table_write (fun i hi => (hc (input v i)).mp (h i hi))
  · rintro ⟨k,w,hw⟩ i hi
    exact (hc (input v i)).mpr (table_read hw i hi)

end LinearTest.DPRM
