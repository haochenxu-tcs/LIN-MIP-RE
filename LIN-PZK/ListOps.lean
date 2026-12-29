import ListTables

/-! List operations used in sampling and in processing finite alphabets. -/
noncomputable section
namespace Bridge
open Fast
open scoped Classical
set_option maxHeartbeats 700000
set_option Elab.async false

namespace Lists
variable {A : Type} (E : A → Word)

theorem len_reverse (xs : List A) : (encode E xs.reverse).length = (encode E xs).length := by
  induction xs with
  | nil => simp
  | cons a xs h => simp [h,Nat.add_comm]

theorem count_code [DecidableEq A] (xs : List A) (a : A) :
    (xs.map (fun b => if b = a then [true] else [])).flatMap id = unary (xs.count a) := by
  induction xs with
  | nil => simp [unary]
  | cons b xs h =>
    by_cases he : b = a
    · subst b; simp [h,unary,List.replicate_succ]
    · simp [h,he,List.count_cons]

theorem dedup_step [DecidableEq A] (xs : List A) (a : A) :
    (a::xs).dedup = if xs.dedup.count a = 0 then a::xs.dedup else xs.dedup := by
  by_cases ha : a ∈ xs
  · simp [List.count_eq_zero,ha,List.dedup_cons_of_mem ha]
  · simp [List.count_eq_zero,ha,List.dedup_cons_of_not_mem ha]

def idxStep (seen : Bool) (b _ : Option Bool) : Bool × Option Bool :=
  if seen || b.getD false then (true,none) else (false,some true)

theorem idx_ignore (w : Word) : zipScan true idxStep w [] = [] := by
  induction w with
  | nil => simp [zipScan]
  | cons b w ih => simp [zipScan,idxStep,ih]

theorem idx_test (w : Word) : zipScan false idxStep w [] = unary (w.idxOf true) := by
  induction w with
  | nil => simp [zipScan,unary]
  | cons b w ih =>
    cases b <;> simp [zipScan,idxStep,idx_ignore,ih,List.idxOf_cons,unary,List.replicate_succ]

end Lists

namespace W
open Lists

variable {e : Env} {A C : Type} {E : A → Word} {F : C → Word}
    {xs : e.X → List A} {a : e.X → A}

theorem repeatCode (h : W e (fun x => E (a x))) {n : e.X → ℕ} (hn : U e n) :
    W e (fun x => encode E (List.replicate (n x) (a x))) :=
  (tabulate (E:=E) (f:=fun x _ => a x) hn (fun z => h.up _ z)).congr
    (fun x => by rw [List.ofFn_const])

theorem mapWith (h : W e (fun x => encode E (xs x))) (g : e.X → A → C)
    (step : ∀ z, let d := cycle e (fun x => (xs x).length) z
      ∀ b : d.X → A, W d (fun y => E (b y)) → W d (fun y => F (g y.1 (b y)))) :
    W e (fun x => encode F ((xs x).map (g x))) := by
  refine (tabulate (E:=F) (f:=fun x i => g x ((xs x).get i)) h.listLen ?_).congr ?_
  · intro z
    let n := fun x => (xs x).length
    have hi := index e n z (unarySmall h.listLen)
    exact step z (fun y => (xs y.1).get y.2)
      ((h.up n z).listGet hi (fun y => y.2.isLt))
  · intro x
    have he := List.map_ofFn (xs x).get (g x)
    rw [List.ofFn_get] at he
    exact congrArg (encode F) he.symm

theorem byList (h : W e (fun x => encode E (xs x))) (out : List A → Word)
    (bound : ∀ l, (out l).length ≤ (encode E l).length)
    (step : ∀ {d : Env} (l : d.X → List A) (b : d.X → A), W d (fun y => out (l y)) →
      W d (fun y => E (b y)) → W d (fun y => out (l y ++ [b y]))) :
    W e (fun x => out (xs x)) := by
  let n := fun x => (xs x).length
  let v := fun x i => out ((xs x).take i)
  have hs : Space e n v := bounded h.small (fun x i _ =>
    (bound _).trans (length_sublist E (List.take_sublist i (xs x))))
  have hz : W e (fun x => v x 0) := by simpa [v] using (W.const (e:=e) (out []))
  apply (W.loop n v h.listLen hz hs ?_).congr (fun x => by simp [n,v])
  have hi := index e n v (unarySmall h.listLen)
  have hj := (h.up n v).listGet hi (fun y => y.2.isLt)
  apply (step (d:=cycle e n v) (fun y => (xs y.1).take y.2.val)
    (fun y => (xs y.1).get y.2) (acc e n v hs) hj).congr
  intro y
  unfold v
  rw [List.take_succ_eq_append_getElem (show y.2.val < (xs y.1).length from y.2.isLt)]
  rfl

theorem reverseItems (h : W e (fun x => encode E (xs x))) :
    W e (fun x => encode E (xs x).reverse) := by
  apply h.byList (fun l => encode E l.reverse) (fun l => (len_reverse E l).le)
  intro d l b hv hb
  exact (hb.frame.append hv).congr fun _ => by rw [List.reverse_concat,encode_cons]

theorem count [DecidableEq A] (he : Function.Injective E)
    (h : W e (fun x => encode E (xs x))) (k : W e (fun x => E (a x))) :
    U e (fun x => (xs x).count (a x)) := by
  let g := fun x (b : A) => if b = a x then [true] else []
  have hw : W e (fun x => encode id ((xs x).map (g x))) := by
    apply h.mapWith g
    intro z d b hb
    have heq := hb.sameCode he (k.up (fun x => (xs x).length) z)
    apply W.split (p:=fun y : d.X => b y = a y.1) heq
    · exact (W.const [true]).congr (fun y => by simp [g,y.2])
    · exact (W.const []).congr (fun y => by simp [g,y.2])
  exact hw.joinList.congr (fun x => count_code (xs x) (a x))

theorem dedup [DecidableEq A] (he : Function.Injective E)
    (h : W e (fun x => encode E (xs x))) : W e (fun x => encode E (xs x).dedup) := by
  apply (h.reverseItems.byList (fun l => encode E l.reverse.dedup) ?_ ?_).congr
    (fun _ => by simp)
  · intro l
    exact (length_sublist E (List.dedup_sublist l.reverse)).trans_eq (len_reverse E l)
  · intro d l b hv hb
    have hc := (hv.count he hb).emptyTest
    let p := fun y => (l y).reverse.dedup.count (b y) = 0
    have hp : B d (fun y => decide (p y)) := hc.congr fun _ => by simp [p,unary]
    apply W.split (p:=p) hp
    · exact ((hb.frame.append hv).cut p).congr fun y => by
        dsimp only
        rw [List.reverse_concat,dedup_step,if_pos y.2,encode_cons]
    · exact (hv.cut (fun x => ¬p x)).congr fun y => by
        dsimp only
        rw [List.reverse_concat,dedup_step,if_neg y.2]

theorem firstTrue {u : e.X → Word} (h : W e u) : U e (fun x => (u x).idxOf true) :=
  (h.scan (.const []) false idxStep).congr fun _ => idx_test _

end W
end Bridge
