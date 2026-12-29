import ListOps

/-!
# Compilation of finite column programs

The fold is compiled on a prefix of the input. Repeating it for each
target position implements the left-to-right scan. A loop of column
programs retains just one row of symbols of the same width.
-/
noncomputable section
namespace Bridge
open Fast LinearTest
open scoped Classical
set_option maxHeartbeats 750000
set_option Elab.async false

namespace Lists
variable {A C S : Type}

def letter (A : Type) [Finite A] : A → Word :=
  letI := Fintype.ofFinite A
  fun a => unary (Fintype.equivFin A a).val

theorem letter_injective (A : Type) [Finite A] : Function.Injective (letter A) := by
  letI := Fintype.ofFinite A
  intro a b h
  apply (Fintype.equivFin A).injective
  apply Fin.ext
  simpa only [letter,unary_length] using congrArg List.length h

theorem finite_cap [Finite A] (E : A → Word) : ∃ m : ℕ, ∀ a, (E a).length ≤ m := by
  letI := Fintype.ofFinite A
  exact ⟨Finset.univ.sup (fun a => (E a).length),fun a => Finset.le_sup
    (f:=fun a => (E a).length) (Finset.mem_univ a)⟩

theorem alphabets (p : Time.Program A C) : Finite A ∧ Finite C := by
  induction p with
  | seq _ _ h k => exact ⟨h.1,k.2⟩
  | both _ _ h k =>
    letI := h.2
    letI := k.2
    exact ⟨h.1,inferInstance⟩
  | loop _ h => exact h
  | _ => exact ⟨inferInstance,inferInstance⟩

theorem fold_eq (step : S → A → S) (m : ℕ) (s : S) (u : Time.Bus A m) :
    Time.fold step m s u = (List.ofFn u).foldl step s := by
  induction m generalizing s with
  | zero => simp [Time.fold]
  | succ m ih =>
    rw [Time.fold,List.ofFn_succ,List.foldl_cons,ih]
    rfl

theorem scan_eq (step : S → A → S × C) (m : ℕ) (s : S) (u : Time.Bus A m)
    (i : Fin m) :
    Time.scan step m s u i =
      (step (((List.ofFn u).take i.val).foldl (fun t a => (step t a).1) s) (u i)).2 := by
  induction m generalizing s with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Time.scan]
    · simp only [Time.scan,Fin.cases_succ,ih,List.ofFn_succ,Fin.val_succ,List.take_succ_cons,
        List.foldl_cons]
      rfl

theorem shift_eq (pad : A) {n : ℕ} (u : Time.Bus A n) :
    List.ofFn (Time.shift pad u) = (List.ofFn u ++ [pad]).tail := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_tail]
    have hi : i < n := by simpa using hi
    unfold Time.shift
    split
    · rename_i h
      rw [List.getElem_append_left (by simpa using h), List.getElem_ofFn]
    · rename_i h
      have he : i+1 = n := by simp at h; omega
      rw [List.getElem_append_right (by simp [he])]
      simp [he]

end Lists

namespace W
open Lists

variable {e : Env} {A C S : Type} {E : A → Word} {F : C → Word}
    {n : e.X → ℕ} {f : ∀ x, Time.Bus A (n x)}

theorem combineFinite [Finite A] [Finite C] (he : Function.Injective E)
    (hf : Function.Injective F) {a : e.X → A} {c : e.X → C}
    (ha : W e (fun x => E (a x))) (hc : W e (fun x => F (c x))) (g : A → C → Word) :
    W e (fun x => g (a x) (c x)) := by
  apply ha.casesKey he
  intro i
  exact ((hc.recode hf (g i)).cut (fun x => a x = i)).congr
    (fun y => congrArg (fun j => g j (c y.1)) y.2.symm)

theorem tableLen (h : W e (fun x => encode E (List.ofFn (f x)))) : U e n :=
  h.listLen.congr fun x => by simp only [List.length_ofFn]

theorem columnMap [Finite A] (he : Function.Injective E) (F : C → Word)
    (h : W e (fun x => encode E (List.ofFn (f x)))) (g : A → C) :
    W e (fun x => encode F (List.ofFn (fun i => g (f x i)))) := by
  apply W.tabulate h.tableLen
  intro z
  have hi := W.index e n z (unarySmall h.tableLen)
  have hu := (h.up n z).fromTab (i:=fun y => y.2) hi
  exact hu.recode he (fun a => F (g a))

theorem columnFold [Finite S] [Finite A] (he : Function.Injective E)
    (h : W e (fun x => encode E (List.ofFn (f x)))) (step : S → A → S) (s : S)
    {m : e.X → ℕ} (hm : U e m) (hb : ∀ x, m x ≤ n x) :
    W e (fun x => letter S (((List.ofFn (f x)).take (m x)).foldl step s)) := by
  let run := fun x i => ((List.ofFn (f x)).take i).foldl step s
  let v := fun x i => letter S (run x i)
  obtain ⟨k,hk⟩ := finite_cap (letter S)
  have hs : Space e m v := bounded (Small.const k) (fun _ _ _ => hk _)
  have hz : W e (fun x => v x 0) := by simpa [v,run] using (W.const (e:=e) (letter S s))
  apply W.loop m v hm hz hs
  have hi := W.index e m v (unarySmall hm)
  have hl (y : (cycle e m v).X) : y.2.val < (List.ofFn (f y.1)).length := by
    simpa using y.2.isLt.trans_le (hb y.1)
  have ha := (h.up m v).listGet hi hl
  have hv : W (cycle e m v) (fun y => letter S (run y.1 y.2.val)) := W.acc e m v hs
  apply (combineFinite (letter_injective S) he hv ha (fun t a => letter S (step t a))).congr
  intro y
  unfold v run
  rw [List.take_succ_eq_append_getElem (hl y),List.foldl_append]
  rfl

end W
end Bridge

namespace Bridge.W
open Fast LinearTest Lists
set_option maxHeartbeats 1100000
set_option Elab.async false

variable {A C : Type}

/-- Both alphabets use fixed bit codes. No choice of a code depends on
    the width. The output code need not be injective. -/
theorem columns (p : Time.Program A C) {e : Env} {n : e.X → ℕ}
    {f : ∀ x, Time.Bus A (n x)} {E : A → Word}
    (he : Function.Injective E) (F : C → Word)
    (h : W e (fun x => encode E (List.ofFn (f x)))) :
    W e (fun x => encode F (List.ofFn (p.eval (n x) (f x)))) := by
  induction p generalizing e with
  | table g => exact columnMap he F h g
  | @scanL A C S _ _ _ s g =>
    let step := fun z a => (g z a).1
    apply W.tabulate h.tableLen
    intro v
    let d := cycle e n v
    have hi := W.index e n v (unarySmall h.tableLen)
    have hu := (h.up n v).fromTab (i:=fun y => y.2) hi
    have hs := columnFold he (h.up n v) step s hi (fun y => y.2.isLt.le)
    apply (combineFinite (letter_injective S) he hs hu (fun z a => F (g z a).2)).congr
    intro y
    exact congrArg F (scan_eq g _ s (f y.1) y.2).symm
  | @report A S _ _ s g =>
    have hz := columnFold he h g s h.tableLen (fun _ => le_rfl)
    have hs : W e (fun x => F (Time.fold g (n x) s (f x))) := by
      apply (hz.recode (letter_injective S) F).congr
      intro x
      rw [fold_eq,List.take_of_length_le (by simp)]
    apply (hs.repeatCode (E:=F) (a:=fun x => Time.fold g (n x) s (f x)) h.tableLen).congr
    intro x
    rw [Time.Program.eval,List.ofFn_const]
  | @next A _ pad =>
    have hu := h.append (W.const (encode E [pad]))
    have hw : W e (fun x => encode E (List.ofFn (Time.shift pad (f x)))) := by
      have hv : W e (fun x => encode E (List.ofFn (f x) ++ [pad])) :=
        hu.congr (fun _ => (encode_append E _ _).symm)
      exact hv.listTail.congr (fun x => congrArg (encode E) (shift_eq pad (f x)).symm)
    exact columnMap he F hw id
  | @seq A D C p q ih jh =>
    letI := (alphabets p).2
    exact jh (letter_injective D) F (ih he (letter D) h)
  | @both A D C p q ih jh =>
    letI := (alphabets p).2
    letI := (alphabets q).2
    have hp := ih he (letter D) h
    have hq := jh he (letter C) h
    apply W.tabulate h.tableLen
    intro v
    have hi := W.index e n v (unarySmall h.tableLen)
    have hu := (hp.up n v).fromTab (i:=fun y => y.2) hi
    have hw := (hq.up n v).fromTab (i:=fun y => y.2) hi
    exact combineFinite (letter_injective D) (letter_injective C) hu hw (fun d c => F (d,c))
  | @loop A p ih =>
    letI := (alphabets p).1
    let run := fun x i => Time.steps (p.eval (n x)) i (f x)
    let v := fun x i => encode E (List.ofFn (run x i))
    obtain ⟨k,hk⟩ := finite_cap E
    have hs : Space e n v := by
      refine bounded ((unarySmall h.tableLen).mul (.const (2*k+1))) ?_
      intro x i _
      simpa only [List.length_ofFn,v] using length_cap E (List.ofFn (run x i)) k (fun a _ => hk a)
    have ha : W (cycle e n v) (fun y => encode E (List.ofFn (run y.1 y.2.val))) := W.acc e n v hs
    have hb : W (cycle e n v) (fun y => v y.1 (y.2.val+1)) := ih he E ha
    have hc : W e (fun x => encode E (List.ofFn (run x (n x)))) := W.loop n v h.tableLen h hs hb
    exact columnMap he F hc id

end Bridge.W

