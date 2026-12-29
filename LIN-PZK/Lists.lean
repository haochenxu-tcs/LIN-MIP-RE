import Packing

/-!
# Building and accessing lists with binary registers

The only expanding loop for a single item appends two bits at each
iteration. An indexed read drops one complete item per iteration.
-/
namespace Bridge
open Fast
set_option maxHeartbeats 500000
set_option Elab.async false

namespace Lists
variable {e : Env} {n : e.X → ℕ} {v : e.X → ℕ → Word}

theorem unarySmall (h : U e n) : Small e n :=
  h.small.below (fun _ => (unary_length _).ge)

theorem bounded {m : e.X → ℕ} (hm : Small e m)
    (h : ∀ x i, i ≤ n x → (v x i).length ≤ m x) : Space e n v := by
  obtain ⟨a,b,k⟩ := hm
  exact ⟨a,b,fun x i hi => (h x i hi).trans (k x)⟩

def unitStep (_ : Unit) (_ _ : Option Bool) : Unit × Option Bool := ((),some true)

theorem unit_scan (w : Word) : zipScan () unitStep w [] = unary w.length := by
  induction w with
  | nil => simp [zipScan,unary]
  | cons b w ih => simp [zipScan,unitStep,ih,unary,List.replicate_succ]

end Lists

namespace W
open Lists
variable {e : Env} {f : e.X → Word}

theorem wordLen (h : W e f) : U e (fun x => (f x).length) :=
  (h.scan (.const []) () unitStep).congr (fun x => unit_scan (f x))

theorem bitAt (h : W e f) {i : e.X → ℕ} (hi : U e i) (hb : ∀ x, i x < (f x).length) :
    B e (fun x => (f x)[i x]'(hb x)) :=
  ((h.scan hi () trimStep).scan (.const []) false frontStep).congr
    (fun x => front_at (f x) _ (hb x))

theorem mark (h : W e f) : W e (fun x => body (f x)) := by
  let n := fun x => (f x).length
  let v := fun x i => body ((f x).take i)
  have hs : Space e n v := by
    apply bounded ((Small.const 2).mul h.small)
    intro x i hi
    simp [v]
  have h0 : W e (fun x => v x 0) := by simpa [v] using (W.const (e:=e) [])
  apply (W.loop n v h.wordLen h0 hs ?_).congr (fun x => by simp [v,n])
  have hi := index e n v h.small
  have hk := (h.up n v).bitAt hi (fun y => y.2.isLt)
  apply (((acc e n v hs).append (.const [true])).append hk).congr
  intro y
  have hl : y.2.val < (f y.1).length := y.2.isLt
  unfold v
  rw [List.take_succ_eq_append_getElem hl,body_append,List.append_assoc]
  rfl

theorem frame (h : W e f) : W e (fun x => item (f x)) :=
  h.mark.append (.const [false])

variable {A : Type} {E : A → Word} {l : e.X → List A}

theorem listLen (h : W e (fun x => encode E (l x))) : U e (fun x => (l x).length) :=
  (h.scan (.const []) false sizeStep).congr (fun x => size_encode E (l x))

theorem listTail (h : W e (fun x => encode E (l x))) :
    W e (fun x => encode E (l x).tail) := by
  apply (h.scan (.const []) (some false) (selectStep true)).congr
  intro x
  cases l x with
  | nil => simp [zipScan]
  | cons a l => exact select_item true (E a) (encode E l)

theorem listDrop (h : W e (fun x => encode E (l x))) {n : e.X → ℕ} (hn : U e n) :
    W e (fun x => encode E ((l x).drop (n x))) := by
  let v := fun x i => encode E ((l x).drop i)
  have hs : Space e n v :=
    bounded h.small (fun x i _ => length_sublist E (List.drop_sublist i (l x)))
  have h0 : W e (fun x => v x 0) := by simpa [v] using h
  apply W.loop n v hn h0 hs
  have ha : W (cycle e n v) (fun y => encode E ((l y.1).drop y.2.val)) := acc e n v hs
  exact ha.listTail.congr (fun y => by simp [v])

theorem listGet (h : W e (fun x => encode E (l x))) {n : e.X → ℕ} (hn : U e n)
    (hb : ∀ x, n x < (l x).length) : W e (fun x => E ((l x)[n x]'(hb x))) := by
  apply ((h.listDrop hn).scan (.const []) (some false) (selectStep false)).congr
  intro x
  rw [List.drop_eq_getElem_cons (hb x)]
  exact select_item false _ _

theorem fromTab {n : e.X → ℕ} {v : ∀ x, Fin (n x) → A}
    (h : W e (fun x => encode E (List.ofFn (v x)))) {i : ∀ x, Fin (n x)}
    (hi : U e (fun x => (i x).val)) : W e (fun x => E (v x (i x))) :=
  (h.listGet hi (fun x => by simp)).congr (fun x => by simp)

end W
end Bridge

namespace Bridge
open Fast

namespace Lists

variable {e : Env} {A : Type} {E : A → Word} {n : e.X → ℕ}
    {f : ∀ x, Fin (n x) → A}

def hist {X A : Type} {n : X → ℕ} (E : A → Word) (f : ∀ x, Fin (n x) → A)
    (x : X) (i : ℕ) : Word := encode E ((List.ofFn (f x)).take i)

theorem hist_eq (x : e.X) {i : ℕ} (hi : i ≤ n x) :
    hist E f x i = encode E (List.ofFn fun j : Fin i => f x (Fin.castLE hi j)) := by
  apply congrArg (encode E)
  apply List.ext_getElem
  · simp [Nat.min_eq_left hi]
  · intro j hj hk
    simp

theorem hist_succ (x : e.X) {i : ℕ} (hi : i < n x) :
    hist E f x (i+1) = hist E f x i ++ item (E (f x ⟨i,hi⟩)) := by
  have hl : i < (List.ofFn (f x)).length := by simpa using hi
  rw [hist,List.take_succ_eq_append_getElem hl,encode_append,encode_cons,encode_nil,
    List.append_nil, List.getElem_ofFn]
  rfl

theorem tabSmall (hn : Small e n)
    (h : ∃ a b : ℕ, ∀ x i, (E (f x i)).length ≤ a * ((e.word x).length+1)^b) :
    Small e (fun x => (encode E (List.ofFn (f x))).length) := by
  obtain ⟨a,b,h⟩ := h
  have hk : Small e (fun x => a * ((e.word x).length+1)^b) := ⟨a,b,fun _ => le_rfl⟩
  apply (hn.mul (((Small.const 2).mul hk).add (.const 1))).below
  intro x
  have he := length_cap E (List.ofFn (f x)) (a * ((e.word x).length+1)^b) (by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact h x i)
  simpa only [List.length_ofFn] using he

theorem histSpace (h : Small e (fun x => (encode E (List.ofFn (f x))).length)) :
    Space e n (hist E f) :=
  bounded h (fun x i _ => length_sublist E (List.take_sublist i (List.ofFn (f x))))

end Lists

namespace W
open Lists

variable {e : Env} {A : Type} {E : A → Word} {n : e.X → ℕ}
    {f : ∀ x, Fin (n x) → A}

/-- Build a table from the preceding entries. Only the strictly earlier
    entries are in the accumulator. -/
theorem buildList (hn : U e n) (hs : Space e n (hist E f))
    (h : W (cycle e n (hist E f)) (fun y => E (f y.1 y.2))) :
    W e (fun x => encode E (List.ofFn (f x))) := by
  have hz : W e (fun x => hist E f x 0) := by
    simpa [hist] using (W.const (e:=e) [])
  have step := ((W.acc e n (hist E f) hs).append h.frame).congr
    (g:=fun y : Σ x, Fin (n x) => hist E f y.1 (y.2.val+1))
    (fun y => (hist_succ (e:=e) (E:=E) (f:=f) y.1 y.2.isLt).symm)
  exact (W.loop n (hist E f) hn hz hs step).congr (fun x => by
    unfold hist
    rw [List.take_of_length_le (show (List.ofFn (f x)).length ≤ n x by simp)])

/-- In an ordinary tabulation the body works with any accumulator.
    Its polynomial size bound follows by running it with the empty word. -/
theorem tabulate (hn : U e n)
    (h : ∀ z, W (cycle e n z) (fun y => E (f y.1 y.2))) :
    W e (fun x => encode E (List.ofFn (f x))) := by
  obtain ⟨a,b,k⟩ := (h (fun _ _ => [])).small
  exact buildList hn (histSpace (tabSmall (unarySmall hn) ⟨a,b,fun x i => k ⟨x,i⟩⟩)) (h _)

theorem toList {l : e.X → List A} (hn : U e (fun x => (l x).length))
    (h : ∀ z, W (cycle e (fun x => (l x).length) z) (fun y => E ((l y.1).get y.2))) :
    W e (fun x => encode E (l x)) :=
  (tabulate (E:=E) (f:=fun x => (l x).get) hn h).congr (fun x => by rw [List.ofFn_get])

end W
end Bridge
