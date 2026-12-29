import StrictLoop

/-! Bounded search, sums and prefix recursion on binary words.
Every loop has both a polynomial bound on its iteration count and
a bound on the lengths of its intermediate accumulator words. -/
noncomputable section
namespace Strict.PT
open Fast (Env Small)
open Bridge (Word W U B N Space cycle unary)
open Bridge.Lists
open Code (enc)
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option Elab.async false

variable {e : Env}

private theorem keepLast (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    (if p i then i.bits else (Nat.findGreatest p (i-1)).bits) =
      (Nat.findGreatest p (i+1-1)).bits := by
  rw [Nat.add_sub_cancel]
  cases i with
  | zero => simp
  | succ j =>
    rw [Nat.findGreatest_succ,Nat.succ_sub_one]
    split <;> rfl

/-- Scan all indices through n, including n. The initial value zero
also covers the case of no hits. -/
theorem greatest {n : e.X → ℕ} {p : e.X → ℕ → Prop} [∀ x, DecidablePred (p x)]
    (h : PT e n) (b : Small e n)
    (k : PT (idx e (fun x => n x+1)) (fun y => decide (p y.1 y.2.val))) :
    PT e (fun x => Nat.findGreatest (p x) (n x)) := by
  intro d q w i
  let m := fun y => n (q y) + 1
  let v := fun y j => (Nat.findGreatest (p (q y)) (j-1)).bits
  have hm : Small d m := (smallSub w b).add (Small.const 1)
  have hu : U d m :=
    N.unary (a:=m) (N.add (a:=n ∘ q) (h d q w i) (.const 1)) hm
  have hs : Space d m v := by
    refine Space.of_bound hm (fun y j hj => ?_)
    unfold v
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans
      ((Nat.findGreatest_le _).trans ((Nat.sub_le _ _).trans hj))
  have flag : B (cycle d m v) (fun y => decide (p (q y.1) y.2.val)) :=
    k (cycle d m v) (fun y => ⟨q y.1,y.2⟩) (fun y => w _)
      (givesIdx (n:=fun x => n x+1) i hm v)
  have ht : W (cycle d m v) (fun y => v y.1 (y.2.val+1)) :=
    (W.switch (e:=cycle d m v) (p:=fun y => p (q y.1) y.2.val) flag
      (U.bin (W.index d m v hm)) (W.acc d m v hs)).congr fun y =>
        keepLast (p (q y.1)) y.2.val
  have init : W d (fun y => v y 0) := (W.const []).congr (fun _ => by simp [v])
  exact (W.loop m v hu init hs ht).congr fun y => by
    change (Nat.findGreatest (p (q y)) (n (q y)+1-1)).bits = _
    rw [Nat.add_sub_cancel]
    rfl

private theorem sumLength (f : ℕ → ℕ) {j n b : ℕ} (hj : j ≤ n)
    (hf : ∀ i < n, (f i).bits.length ≤ b) :
    (∑ i ∈ Finset.range j, f i).bits.length ≤ n+b := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  have h := Finset.sum_le_card_nsmul (Finset.range j) f (2^b) (fun i hi =>
    (Nat.size_le.mp ((Nat.size_eq_bits_len _).ge.trans
      (hf i ((Finset.mem_range.mp hi).trans_le hj)))).le)
  rw [Finset.card_range,smul_eq_mul] at h
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (hj.trans_lt Nat.lt_two_pow_self) (by positivity))

/-- The terms may be exponentially large. The bound on the number of
digits in one term is obtained by running the body on a dummy accumulator. -/
theorem sumRange {n : e.X → ℕ} {f : e.X → ℕ → ℕ}
    (h : PT e n) (b : Small e n)
    (k : PT (idx e n) (fun y => f y.1 y.2.val)) :
    PT e (fun x => ∑ i ∈ Finset.range (n x), f x i) := by
  intro d q w i
  let m := n ∘ q
  let v := fun y j => (∑ i ∈ Finset.range j, f (q y) i).bits
  have hm : Small d m := smallSub w b
  have hu : U d m := N.unary (a:=m) (h d q w i) hm
  have term (a : d.X → ℕ → Word) :
      N (cycle d m a) (fun y => f (q y.1) y.2.val) :=
    k (cycle d m a) (fun y => ⟨q y.1,y.2⟩) (fun y => w _) (givesIdx i hm a)
  have hs : Space d m v := by
    obtain ⟨a,c,t⟩ := (term (fun _ _ => [])).small
    have hb : Small d (fun y => a * ((d.word y).length+1)^c) := ⟨a,c,fun _ => le_rfl⟩
    exact Space.of_bound (hm.add hb) fun y j hj =>
      sumLength _ hj (fun r hr => t ⟨y,⟨r,hr⟩⟩)
  have initial : W d (fun y => v y 0) := (W.const []).congr fun _ => by simp [v]
  apply W.loop m v hu initial hs
  exact (N.add (e:=cycle d m v) (a:=fun y => ∑ i ∈ Finset.range y.2.val, f (q y.1) i)
    (b:=fun y => f (q y.1) y.2.val) (W.acc d m v hs) (term v)).congr
      fun y => by simp only [v,Finset.sum_range_succ]

private theorem tupleBound {I : Type} [Finite I] {r : I → ℕ} {b : ℕ}
    (h : ∀ j, (r j).size ≤ b) :
    (enc r).length ≤ (enum I).length * (2*b+1) := by
  change (encode enc ((enum I).map r)).length ≤ _
  have hl := length_cap enc ((enum I).map r) b (by
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_eq_bits_len _).le.trans (h j))
  rwa [List.length_map] at hl

/-- At stage i the available record is the encoded table of stages
strictly below i. Each row contains a fixed finite tuple of integers. -/
theorem «prefix» {I : Type} [Finite I] (n : e.X → ℕ)
    {v : ∀ x, Fin (n x) → I → ℕ}
    (hn : PT e n) (hb : Small e n)
    (hw : ∃ a b : ℕ, ∀ x i j, (v x i j).size ≤ a * ((e.word x).length+1)^b)
    (h : PT (past e n v) (fun y => v y.1 y.2)) :
    PT e (fun x => List.ofFn (v x)) := by
  intro d q w i
  let m := n ∘ q
  let t := fun y => v (q y)
  let a := hist enc t
  have hm : Small d m := smallSub w hb
  have hu : U d m := N.unary (a:=m) (hn d q w i) hm
  have hs : Space d m a := by
    obtain ⟨c,k,wid⟩ := hw
    have h₀ : Small d (fun y => c * ((d.word y).length+1)^k) := ⟨c,k,fun _ => le_rfl⟩
    obtain ⟨A,B,H⟩ := (Small.const (enum I).length).mul
      (((Small.const 2).mul h₀).add (Small.const 1))
    apply histSpace (e:=d) (E:=enc) (f:=t)
    refine tabSmall hm ⟨A,B,fun y j => ?_⟩
    exact (tupleBound (r:=t y j) (fun u => wid _ _ u)).trans (by rw [w]; exact H y)
  refine W.buildList hu hs ?_
  refine h (cycle d m a) (fun y => ⟨q y.1,y.2⟩) (fun y => w _) ?_
  rintro g (hg | hg)
  · exact givesIdx i hm a _ hg
  · refine (W.acc d m a hs).congr ?_
    intro y
    refine (hist_eq (e:=d) (E:=enc) (f:=t) y.1 y.2.isLt.le).trans ?_
    exact (eq_of_heq (hg ⟨q y.1,y.2⟩)).symm

end Strict.PT
