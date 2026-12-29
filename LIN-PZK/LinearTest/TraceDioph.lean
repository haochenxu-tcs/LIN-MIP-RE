import LinearTest.TraceTable
import LinearTest.PackedProduct

/-! # Finite conjunctions and the Diophantine description of an entire trace -/
namespace LinearTest.DPRM
open Dioph

variable {α β γ ι : Type}

theorem both {P Q : (γ → ℕ) → Prop} (hp : Dioph P) (hq : Dioph Q) :
    Dioph (fun v => P v ∧ Q v) := Dioph.inter hp hq

theorem list_dioph (L : List ι) (P : ι → (γ → ℕ) → Prop) (h : ∀ i, Dioph (P i)) :
    Dioph (fun v => ∀ i ∈ L, P i v) := by
  induction L with
  | nil =>
    refine (eq_dioph (const_dioph 0) (const_dioph 0)).ext ?_
    intro v
    simp
  | cons a l ih =>
    refine (both (h a) ih).ext ?_
    intro v
    simp

theorem all_dioph [Fintype ι] (P : ι → (γ → ℕ) → Prop) (h : ∀ i, Dioph (P i)) :
    Dioph (fun v => ∀ i, P i v) := by
  classical
  exact (list_dioph Finset.univ.toList P h).ext (fun v => by simp)

theorem window_dioph {n k x : (γ → ℕ) → ℕ} (hn : DiophFn n) (hk : DiophFn k)
    (hx : DiophFn x) : Dioph (fun v => Window (n v) (k v) (x v)) :=
  (small_dioph hn hk hx).ext (fun _ => small_iff)

theorem column_dioph {n k x : (γ → ℕ) → ℕ} {w : (γ → ℕ) → ι → ℕ}
    (hn : DiophFn n) (hk : DiophFn k) (hw : ∀ j, DiophFn (fun v => w v j)) (a : ι)
    (hx : DiophFn x) : Dioph (fun v => Column (n v) (k v) (w v) a (x v)) :=
  both (lt_dioph hx (pow_dioph (const_dioph 2) hk))
    (eq_dioph (hw a) (mul_dioph hx (ones_dioph hn (base_dioph hk) fun _ => trace_base _)))

def Products : Prop :=
  ∀ {γ : Type} {n k x y z : (γ → ℕ) → ℕ}, DiophFn n → DiophFn k →
    DiophFn x → DiophFn y → DiophFn z →
    Dioph (fun v => Small (n v) (k v) (x v) ∧ Small (n v) (k v) (y v) ∧
      Small (n v) (k v) (z v) ∧ Product (n v) (k v) (x v) (y v) (z v))

theorem Gate.packed_dioph (hp : Products)
    {n k : (γ → ℕ) → ℕ} {w : (γ → ℕ) → ι → ℕ}
    (hn : DiophFn n) (hk : DiophFn k) (hw : ∀ j, DiophFn (fun v => w v j)) (g : Gate ι) :
    Dioph (fun v => g.Packed (n v) (k v) (w v)) := by
  cases g with
  | lit a m => exact column_dioph hn hk hw a (const_dioph m)
  | eq a b => exact eq_dioph (hw a) (hw b)
  | plus a b c => exact eq_dioph (hw c) (add_dioph (hw a) (hw b))
  | times a b c =>
    refine (hp hn hk (hw a) (hw b) (hw c)).ext ?_
    intro v
    simp only [Set.mem_setOf_eq, Gate.Packed, Window,small_iff]

theorem table_dioph [Fintype α] [Fintype β] (hp : Products)
    (gs : List (Gate (Wire α β))) {v : (γ → ℕ) → α → ℕ}
    {n k : (γ → ℕ) → ℕ} {w : (γ → ℕ) → Wire α β → ℕ}
    (hv : ∀ a, DiophFn (fun z => v z a)) (hn : DiophFn n) (hk : DiophFn k)
    (hw : ∀ a, DiophFn (fun z => w z a)) :
    Dioph (fun z => Table gs (v z) (n z) (k z) (w z)) := by
  have hb := base_dioph hk
  unfold Table
  exact both (le_dioph hn (pow_dioph (const_dioph 2) hk)) <|
    both (eq_dioph (add_dioph (mul_dioph (sub_dioph hb (const_dioph 1)) (hw (.inl none)))
      (mul_dioph hb (ones_dioph hn hb fun _ => trace_base _))) (mul_dioph hn (pow_dioph hb hn))) <|
    both (all_dioph _ (fun a => column_dioph hn hk hw _ (hv a))) <|
    both (all_dioph _ (fun a => window_dioph hn hk (hw a))) <|
    list_dioph gs _ (fun g => g.packed_dioph hp hn hk hw)

theorem bounded_of_products (hp : Products) : BoundedAll := by
  intro α inst f P hf hP
  obtain ⟨β,fb,gs,hgs⟩ := circuit hP
  letI : Fintype β := fb
  let γ := α ⊕ Option (Wire α β)
  let v : (γ → ℕ) → α → ℕ := fun z => z ∘ Sum.inl
  let w : (γ → ℕ) → Wire α β → ℕ := fun z a => z (.inr (some a))
  have ht := table_dioph hp gs (v := v) (w := w)
    (fun a => proj_dioph (α := γ) (Sum.inl a)) (reindex_diophFn (β := γ) Sum.inl hf)
    (proj_dioph (α := γ) (Sum.inr none)) (fun a => proj_dioph (α := γ) (Sum.inr (some a)))
  refine (ex_dioph ht).ext ?_
  intro x
  refine Iff.trans ?_ (tables_iff (P := P) gs hgs x (f x)).symm
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u none,u ∘ some,hu⟩
  · rintro ⟨k,y,hy⟩
    exact ⟨fun a => a.elim k y,hy⟩

theorem bounded_all : BoundedAll :=
  bounded_of_products (fun hn hk hx hy hz => product_dioph hn hk hx hy hz)

end LinearTest.DPRM
