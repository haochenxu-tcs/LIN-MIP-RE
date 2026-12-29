import Mathlib.Computability.Halting
import Mathlib.NumberTheory.Dioph

/-!
# Enumerating witnesses of a Diophantine set

Only finitely many of the potentially unrestricted witness indices occur
in a given polynomial. A single natural number codes all those coordinates.
Evaluation uses pairs of natural numbers representing integer differences.
-/

namespace LinearTest.DPRM

/-- Code a tuple by nested pairs. The last tail is zero. -/
def tupleCode : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, v => Nat.pair (v 0) (tupleCode n (fun i => v i.succ))

private def field : ℕ → ℕ → ℕ
  | 0, v => v.unpair.1
  | i+1, v => field i v.unpair.2

def tupleDecode (n v : ℕ) : Fin n → ℕ := fun i => field i.val v

private theorem field_prim (i : ℕ) : Primrec (field i) := by
  induction i with
  | zero => exact Primrec.nat_iff.mpr .left
  | succ i ih => exact ih.comp (Primrec.nat_iff.mpr .right)

theorem tupleDecode_prim (n : ℕ) : Primrec (tupleDecode n) := by
  apply Primrec.fin_curry.mpr
  have ha : Primrec₂ (fun (i : Fin n) (v : ℕ) => tupleDecode n v i) :=
    Primrec.fin_curry₁.mpr (fun i => field_prim i.val)
  exact ha.swap

theorem tupleDecode_code (n : ℕ) (v : Fin n → ℕ) :
    tupleDecode n (tupleCode n v) = v := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tupleCode, tupleDecode, field]
    · have h := congrFun (ih (fun i => v i.succ)) j
      simpa only [tupleCode, tupleDecode, Fin.val_succ, field, Nat.unpair_pair] using h

private theorem support {α : Type} {f : (α → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ s : Finset α, ∀ x y : α → ℕ, (∀ i ∈ s, x i = y i) → f x = f y := by
  classical
  induction hf with
  | proj i => exact ⟨{i}, fun x y h => congrArg _ (h i (Finset.mem_singleton_self _))⟩
  | const _ => exact ⟨∅, fun _ _ _ => rfl⟩
  | sub _ _ ih jh | mul _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun x y h => ?_⟩
    dsimp only
    rw [hs x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht x y (fun i hi => h i (Finset.mem_union_right _ hi))]

variable {X α : Type} [Primcodable X]

private theorem int_eval {f : (α → ℕ) → ℤ} (hf : IsPoly f)
    (x : X → α → ℕ) (hx : ∀ i, Primrec (fun z => x z i)) :
    ∃ a b : X → ℕ, Primrec a ∧ Primrec b ∧ ∀ z, f (x z) = (a z : ℤ) - b z := by
  induction hf with
  | proj i => exact ⟨_, fun _ => 0, hx i, Primrec.const _, fun _ => by simp⟩
  | const n => exact ⟨_, _, Primrec.const n.toNat, Primrec.const (-n).toNat,
      fun _ => (Int.toNat_sub_toNat_neg n).symm⟩
  | sub _ _ ih jh =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    obtain ⟨c,d,hc,hd,k⟩ := jh
    refine ⟨_, _, Primrec.nat_add.comp ha hd, Primrec.nat_add.comp hb hc, fun z => ?_⟩
    simp only [h, k, Nat.cast_add]
    ring
  | mul _ _ ih jh =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    obtain ⟨c,d,hc,hd,k⟩ := jh
    refine ⟨_, _, Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd),
      Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc), fun z => ?_⟩
    simp only [h, k, Nat.cast_add, Nat.cast_mul]
    ring

private theorem eventual_eq {a b : X × ℕ → ℕ} (ha : Primrec a) (hb : Primrec b) :
    REPred (fun z => ∃ t, a (z,t) = b (z,t)) := by
  have hp : Computable₂ (fun z t => a (z,t) == b (z,t)) :=
    (Primrec.beq.comp ha hb).to_comp.to₂
  refine (Partrec.rfind hp.partrec₂).dom_re.of_eq fun z => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨t, ht, _⟩
    exact ⟨t, by simpa using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simp [ht], fun _ => trivial⟩

/-- Pullback of a Diophantine set along primitive recursive coordinates.
The witness type in Mathlib's Dioph definition need not be finite. -/
theorem dioph_re {P : (α → ℕ) → Prop} (hp : Dioph P)
    (x : X → α → ℕ) (hx : ∀ i, Primrec (fun z => x z i)) :
    REPred (fun z => P (x z)) := by
  classical
  obtain ⟨β, p, h⟩ := hp
  obtain ⟨s, hs⟩ := support p.isPoly
  let e := Fintype.equivFin s
  let w (m : ℕ) (b : β) := if hb : Sum.inr b ∈ s then
      tupleDecode (Fintype.card s) m (e ⟨Sum.inr b, hb⟩) else 0
  let v (z : X × ℕ) := Sum.elim (x z.1) (w z.2)
  have hv (i : α ⊕ β) : Primrec (fun z => v z i) := by
    cases i with
    | inl a => exact (hx a).comp Primrec.fst
    | inr b =>
      by_cases hb : Sum.inr b ∈ s
      · simpa only [v, Sum.elim_inr, w, dif_pos hb] using
          Primrec.fin_app.comp ((tupleDecode_prim (Fintype.card s)).comp
            (Primrec.snd (α := X))) (Primrec.const (e ⟨Sum.inr b,hb⟩))
      · simp only [v, Sum.elim_inr, w, dif_neg hb]
        exact Primrec.const _
  obtain ⟨a, b, ha, hb, he⟩ := int_eval p.isPoly v hv
  refine (eventual_eq ha hb).of_eq fun z => ?_
  rw [h]
  have hc (m : ℕ) : a (z,m) = b (z,m) ↔ p (v (z,m)) = 0 := by
    rw [he, sub_eq_zero, Nat.cast_inj]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨w m, (hc m).mp hm⟩
  · rintro ⟨t, ht⟩
    let y := fun i => Sum.elim (x z) t (e.symm i).val
    let m := tupleCode (Fintype.card s) y
    refine ⟨m, (hc m).mpr ((hs _ (Sum.elim (x z) t) ?_).trans ht)⟩
    rintro (i|i) hi
    · rfl
    · simp [v, w, hi, m, tupleDecode_code, y]

end LinearTest.DPRM
