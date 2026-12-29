import PZK

/-!
A polynomial clock internal to a finite binary stack machine. Each extra
factor n+1 is implemented by two stacks, transferring one token per tick
and exchanging the role of the two stacks on the next tick. No transition
has access to n, the external fuel, or a stack length.
-/
namespace PZK.CountAccess

noncomputable section

private abbrev W := List Bool
private abbrev B := Option Bool
private def heads {I : Type} (s : I → W) := fun i => (s i).head?
private def bump {I : Type} (s p : I → W) := fun i => p i ++ (s i).tail

private theorem restore (w : W) : w.head?.toList ++ w.tail = w := by
  cases w <;> rfl

private theorem small (v : B) : v.toList.length ≤ 1 := by
  cases v <;> simp

private theorem keep {I : Type} (s : I → W) :
    bump s (fun i => (heads s i).toList) = s := funext fun _ => restore _

private structure Timer (f : ℕ → ℕ) where
  Q : Type
  I : Type
  [fq : Fintype Q]
  [fi : Fintype I]
  start : Q
  mark : I → Bool
  tick : Q → (I → B) → Q × (I → W)
  lim : ∀ q a i, ((tick q a).2 i).length ≤ 2
  done : Q → (I → B) → Bool
  left : Q → (I → W) → ℕ
  init : ∀ n, left start (fun i => List.replicate (if mark i then n else 0) false) = f n
  stop : ∀ q s, done q (heads s) = true ↔ left q s = 0
  down : ∀ q s, 0 < left q s →
    left (tick q (heads s)).1 (bump s (tick q (heads s)).2) + 1 = left q s

attribute [local instance] Timer.fq Timer.fi

private def base (C : ℕ) : Timer (fun _ => C) where
  Q := Fin (C+1)
  I := Empty
  start := ⟨C,by omega⟩
  mark := Empty.elim
  tick q _ := (⟨q.val - 1,by omega⟩, Empty.elim)
  lim _ _ i := i.elim
  done q _ := decide (q.val = 0)
  left q _ := q.val
  init _ := rfl
  stop q _ := decide_eq_true_iff
  down _ _ h := Nat.sub_add_cancel h

namespace Timer
variable {f : ℕ → ℕ} (T : Timer f)

private def step (q : T.Q × Bool) (a : T.I ⊕ Bool → B) :
    (T.Q × Bool) × (T.I ⊕ Bool → W) :=
  if (a (.inr q.2)).isSome then
    (q, Sum.elim (fun i => (a (.inl i)).toList)
      (fun i => if i = q.2 then [] else false :: (a (.inr i)).toList))
  else
    let t := T.tick q.1 (a ∘ Sum.inl)
    ((t.1,!q.2), Sum.elim t.2 (fun i => (a (.inr i)).toList))

private theorem step_lim (q : T.Q × Bool) (a : T.I ⊕ Bool → B) (i) :
    ((T.step q a).2 i).length ≤ 2 := by
  unfold step
  split
  · cases i with
    | inl i => exact (small _).trans (by decide)
    | inr i =>
      simp only [Sum.elim_inr]
      split
      · decide
      · exact Nat.succ_le_succ (small _)
  · cases i with
    | inl i => exact T.lim _ _ _
    | inr i => exact (small _).trans (by decide)

private def time (q : T.Q × Bool) (s : T.I ⊕ Bool → W) :=
  let t := T.left q.1 (s ∘ Sum.inl)
  let a := (s (.inr q.2)).length
  let b := (s (.inr (!q.2))).length
  if t = 0 then 0 else (t-1)*(a+b+1)+a+1

private theorem time_init (n : ℕ) :
    T.time (T.start,true)
      (fun i => List.replicate (if Sum.elim T.mark id i then n else 0) false) = f n * (n+1) := by
  unfold time
  have h := T.init n
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, id_eq, Bool.not_true, if_true,
    Bool.false_eq_true, if_false, List.length_replicate, Nat.add_zero, h]
  cases f n <;> simp [Nat.succ_mul, Nat.add_assoc]

private theorem time_zero (q : T.Q × Bool) (s : T.I ⊕ Bool → W) :
    T.time q s = 0 ↔ T.left q.1 (s ∘ Sum.inl) = 0 := by
  simp [time]

private theorem time_down (q : T.Q × Bool) (s : T.I ⊕ Bool → W) (h : 0 < T.time q s) :
    T.time (T.step q (heads s)).1 (bump s (T.step q (heads s)).2) + 1 = T.time q s := by
  let u := s ∘ (Sum.inl : T.I → T.I ⊕ Bool)
  let t := T.left q.1 u
  have ht : t ≠ 0 := mt (T.time_zero q s).mpr (Nat.ne_of_gt h)
  cases hx : s (.inr q.2) with
  | cons x xs =>
    let p : T.I ⊕ Bool → W := Sum.elim (fun i => (heads s (.inl i)).toList)
      (fun i => if i = q.2 then [] else false :: (heads s (.inr i)).toList)
    have hs : T.step q (heads s) = (q,p) := by simp [step,heads,hx,p]
    have hu : bump s p ∘ Sum.inl = u := funext fun _ => restore _
    have ha : bump s p (.inr q.2) = xs := by simp [bump,p,hx]
    have hb : bump s p (.inr (!q.2)) = false :: s (.inr (!q.2)) := by
      have hn : (!q.2) ≠ q.2 := by cases q.2 <;> decide
      simp only [bump,p,Sum.elim_inr,if_neg hn,heads,List.cons_append,restore]
    rw [hs]
    simp only [time,hu,ha,hb,hx,List.length_cons]
    change (if t = 0 then 0 else _) + 1 = (if t = 0 then 0 else _)
    simp only [if_neg ht]
    rw [show xs.length + (s (.inr (!q.2))).length.succ =
      xs.length + 1 + (s (.inr (!q.2))).length by omega]
    simp only [Nat.add_assoc]
    rfl
  | nil =>
    let z := T.tick q.1 (heads u)
    let p : T.I ⊕ Bool → W := Sum.elim z.2 (fun i => (heads s (.inr i)).toList)
    have hs : T.step q (heads s) = ((z.1,!q.2),p) := by
      unfold step
      rw [if_neg (by simp [heads,hx])]
      rfl
    have hu : bump s p ∘ Sum.inl = bump u z.2 := rfl
    have ha (i) : bump s p (.inr i) = s (.inr i) := restore _
    have hz : T.left z.1 (bump u z.2) + 1 = t := T.down _ _ (Nat.pos_of_ne_zero ht)
    rw [hs]
    simp only [time,hu,ha,Bool.not_not,hx,List.length_nil,Nat.add_zero,Nat.zero_add]
    change (if T.left z.1 (bump u z.2) = 0 then 0 else _) + 1 = (if t = 0 then 0 else _)
    have ht' : T.left q.1 (s ∘ Sum.inl) = t := rfl
    rw [if_neg ht, ht', ← hz, Nat.add_sub_cancel]
    cases T.left z.1 (bump u z.2) <;> simp [Nat.succ_mul, Nat.add_assoc]

private def times : Timer (fun n => f n * (n+1)) where
  Q := T.Q × Bool
  I := T.I ⊕ Bool
  start := (T.start,true)
  mark := Sum.elim T.mark id
  tick := T.step
  lim := T.step_lim
  done q a := T.done q.1 (a ∘ Sum.inl)
  left := T.time
  init := T.time_init
  stop q s := (T.stop _ (s ∘ Sum.inl)).trans (T.time_zero q s).symm
  down := T.time_down
end Timer

private def clock (C : ℕ) : ∀ D : ℕ, Timer (fun n => C*(n+1)^D)
  | 0 => by simpa only [pow_zero,mul_one] using base C
  | d+1 => by simpa only [pow_succ,← mul_assoc] using (clock C d).times


open LinearTest.PolyStack

/-- Any simulated stack that is an input of zero bits has a virtual
all-zero tail. In t remaining steps, t zeros are enough. -/
private def look (z : Bool) (a : B) : B :=
  if z && a.isNone then some false else a

private def Tail (z : Bool) (r : ℕ) (w v : W) : Prop :=
  if z then ∃ n, r ≤ n ∧ w = v ++ List.replicate n false else w = v

private theorem Tail.head {z : Bool} {r : ℕ} {w v : W} (h : Tail z (r+1) w v) :
    w.head? = look z v.head? := by
  cases z with
  | false => exact congrArg List.head? h
  | true =>
    obtain ⟨n,hn,rfl⟩ := h
    cases n
    · omega
    · cases v <;> rfl

private theorem Tail.next {z : Bool} {r : ℕ} {w v : W} (h : Tail z (r+1) w v) (p : W) :
    Tail z r (p ++ w.tail) (p ++ v.tail) := by
  cases z with
  | false => exact congrArg (fun u => p ++ List.tail u) h
  | true =>
    obtain ⟨n,hn,rfl⟩ := h
    cases v with
    | nil =>
      cases n with
      | zero => omega
      | succ n => exact ⟨n,by omega,by simp [List.replicate_succ]⟩
    | cons b v => exact ⟨n,by omega,by simp⟩

private def view (M : Machine) (a : M.Stack → B) :=
  fun i : M.Stack => look (decide (i.val = 1 ∨ i.val = 2)) (a i)

/-- The four groups of stacks are the original input, a reversing buffer,
the stacks of the simulated program and the timer stacks. -/
private abbrev Bank (M : Machine) {f : ℕ → ℕ} (T : Timer f) (A : Type) :=
  A × A × (M.Stack → A) × (T.I → A)

private abbrev Control (M : Machine) {f : ℕ → ℕ} (T : Timer f) (k : ℕ) :=
  Bool ⊕ (Fin M.states × T.Q) ⊕ Option (Fin (k+1))

private abbrev BitsOut := List (Fin 2)
private abbrev State (M : Machine) {f : ℕ → ℕ} (T : Timer f) (k : ℕ) :=
  Control M T k × Bank M T W × BitsOut

private def top (M : Machine) {f : ℕ → ℕ} (T : Timer f) (s : Bank M T W) : Bank M T B :=
  (s.1.head?,s.2.1.head?,heads s.2.2.1,heads s.2.2.2)

private def move (M : Machine) {f : ℕ → ℕ} (T : Timer f) (s p : Bank M T W) : Bank M T W :=
  (p.1 ++ s.1.tail,p.2.1 ++ s.2.1.tail,bump s.2.2.1 p.2.2.1,bump s.2.2.2 p.2.2.2)

private def mark {f : ℕ → ℕ} (T : Timer f) (n : ℕ) :=
  fun i => List.replicate (if T.mark i then n else 0) false

private def initialStack (M : Machine) (w : W) (i : M.Stack) : W := if i.val = 0 then w else []

variable (M : Machine) {f : ℕ → ℕ} (T : Timer f) (k : ℕ)

private def cmd (q : Control M T k) (a : Bank M T B) : State M T k :=
  match q with
  | .inl false =>
    match a.1 with
    | some b =>
      (.inl false, ([],b :: a.2.1.toList,fun _ => [], fun i =>
          if T.mark i then false :: (a.2.2.2 i).toList else []),[])
    | none =>
      (.inl true, ([],a.2.1.toList,fun _ => [],fun i => (a.2.2.2 i).toList),[])
  | .inl true =>
    match a.2.1 with
    | some b =>
      (.inl true, ([],[],fun i =>
        if i.val = 0 then b :: (a.2.2.1 i).toList else [],fun i => (a.2.2.2 i).toList),[])
    | none =>
      (.inr (.inl (M.initial,T.start)), ([],[],fun i =>
        (a.2.2.1 i).toList,fun i => (a.2.2.2 i).toList),[])
  | .inr (.inl (q,r)) =>
    if T.done r a.2.2.2 then
      (.inr (.inr (some ⟨k,by omega⟩)),([],[],fun _ => [],fun _ => []),[])
    else
      let u := M.table (q, view M a.2.2.1)
      let d := T.tick r a.2.2.2
      (.inr (.inl (u.1,d.1)),([],[],u.2.1,d.2), u.2.2.map (fun _ => 0))
  | .inr (.inr (some i)) =>
    if h : i.val = 0 then (.inr (.inr none),([],[],fun _ => [],fun _ => []),[1])
    else (.inr (.inr (some ⟨i.val-1,by omega⟩)),([],[],fun _ => [],fun _ => []),[0])
  | .inr (.inr none) => (.inr (.inr none),([],[],fun _ => [],fun _ => []),[])

private def advance (s : State M T k) : State M T k :=
  let a := cmd M T k s.1 (top M T s.2.1)
  (a.1,move M T s.2.1 a.2.1,a.2.2 ++ s.2.2)

private def Valid (a : State M T k) : Prop :=
  a.2.1.1.length ≤ 2 ∧ a.2.1.2.1.length ≤ 2 ∧
    (∀ i, (a.2.1.2.2.1 i).length ≤ 2) ∧ (∀ i, (a.2.1.2.2.2 i).length ≤ 2) ∧
    a.2.2.length ≤ 1

private theorem valid (q : Control M T k) (a : Bank M T B) :
    Valid M T k (cmd M T k q a) := by
  have hs (b : B) : b.toList.length ≤ 2 := (small b).trans (by decide)
  rcases q with (_|_) | (⟨q,r⟩|(_|i))
  all_goals simp only [Valid,cmd]
  all_goals try split
  all_goals simp only [List.length_nil,List.length_cons,List.length_map]
  all_goals first | exact ⟨by decide,by decide,M.push_bound _,T.lim _ _,M.emit_bound _⟩ |
    (refine ⟨by decide,?_,?_,?_,by decide⟩
     all_goals try intro i
     all_goals try split
     all_goals first | exact Nat.succ_le_succ (small _) | exact hs _ | decide)

private theorem stopped (s : Bank M T W) (o : BitsOut) (n : ℕ) :
    ((advance M T k)^[n] (.inr (.inr none),s,o)).2.2 = o := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _

private theorem trailer (s : Bank M T W) (o : BitsOut) (n j : ℕ) (hj : j ≤ k) :
    ((advance M T k)^[j+1+n] (.inr (.inr (some ⟨j,Nat.lt_succ_of_le hj⟩)),s,o)).2.2 =
      1 :: (List.replicate j 0 ++ o) := by
  induction j generalizing s o with
  | zero =>
    rw [Nat.add_comm 1 n,Function.iterate_succ_apply]
    exact stopped M T k _ _ _
  | succ j ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    have h : j ≤ k := by omega
    specialize ih (move M T s ([],[],fun _ => [],fun _ => [])) (0 :: o) h
    rw [show List.replicate (j+1) (0 : Fin 2) = List.replicate j 0 ++ [0] by
      rw [List.replicate_add]; rfl,List.append_assoc]
    exact ih

private theorem zeros (o : List (Fin M.alphabet)) (j : ℕ) :
    o.map (fun _ => (0 : Fin 2)) ++ List.replicate j 0 =
      List.replicate (o.length+j) 0 := by
  induction o with
  | nil => simp
  | cons a l h =>
    simp only [List.map_cons,List.cons_append,h,List.length_cons,Nat.succ_add,List.replicate_succ]

private theorem sim (m n : ℕ) (q : T.Q) (v : M.Stack → W) (w : T.I → W) (c : M.Config)
    (hc : T.left q w = m)
    (hv : ∀ i : M.Stack, Tail (decide (i.val = 1 ∨ i.val = 2)) m (c.2.1 i) (v i)) :
    ((advance M T k)^[m+(1+(k+1+n))]
      (.inr (.inl (c.1,q)),([],[],v,w),List.replicate c.2.2.length 0)).2.2 =
    1 :: List.replicate (k + (M.step^[m] c).2.2.length) 0 := by
  induction m generalizing q v w c with
  | zero =>
    have hd := (T.stop q w).mpr hc
    rw [Nat.zero_add,Nat.add_comm 1,Function.iterate_succ_apply]
    simp only [advance,cmd,top,hd,if_true,List.nil_append,Function.iterate_zero_apply]
    rw [trailer M T k _ _ n k le_rfl,List.replicate_add]
  | succ m ih =>
    have hd : ¬ T.done q (heads w) = true := by rw [T.stop,hc]; omega
    have hv' : view M (heads v) = (M.see c).2 := funext fun i => (hv i).head.symm
    let d := T.tick q (heads w)
    let e := M.table (M.see c)
    have hn : T.left d.1 (bump w d.2) = m := by
      apply Nat.succ.inj
      exact (T.down q w (by omega)).trans hc
    have hw (i : M.Stack) : Tail (decide (i.val = 1 ∨ i.val = 2)) m
        ((M.step c).2.1 i) (bump v e.2.1 i) := (hv i).next _
    have he : advance M T k (.inr (.inl (c.1,q)),([],[],v,w),List.replicate c.2.2.length 0) =
        (.inr (.inl ((M.step c).1,d.1)),([],[],bump v e.2.1,bump w d.2),
           List.replicate (M.step c).2.2.length 0) := by
      simp only [advance,cmd,top,hd,Bool.false_eq_true,if_false,hv',zeros,Machine.step,List.length_append]
      rfl
    rw [Nat.succ_add,Function.iterate_succ_apply,he,Function.iterate_succ_apply M.step]
    exact ih d.1 _ _ (M.step c) hn hw

private theorem reverse_input (y x : W) (w : T.I → W) (n : ℕ) :
    (advance M T k)^[y.length+1+n] (.inl true,([],y,initialStack M x,w),[]) =
    (advance M T k)^[n] (.inr (.inl (M.initial,T.start)),
       ([],[],initialStack M (y.reverse ++ x),w),[]) := by
  induction y generalizing x with
  | nil =>
    rw [List.length_nil,Nat.add_comm 1 n,Function.iterate_succ_apply]
    simp only [advance,cmd,top,move,List.head?_nil,keep]
    rfl
  | cons b y ih =>
    have h : bump (initialStack M x) (fun i : M.Stack =>
        if i.val = 0 then b :: (heads (initialStack M x) i).toList else []) =
            initialStack M (b :: x) := by
      funext i
      by_cases hi : i.val = 0 <;> simp [bump,initialStack,heads,hi,restore]
    rw [List.length_cons,show y.length+1+1+n=(y.length+1+n).succ by omega,Function.iterate_succ_apply]
    simp only [advance,cmd,top,List.head?_cons,move,h,keep,List.reverse_cons,List.append_assoc]
    exact ih (b::x)

private theorem read_input (y x : W) (j n : ℕ) :
    (advance M T k)^[y.length+1+n] (.inl false,(y,x,initialStack M [],mark T j),[]) =
    (advance M T k)^[n] (.inl true,
       ([],y.reverse ++ x,initialStack M [],mark T (j+y.length)),[]) := by
  induction y generalizing x j with
  | nil =>
    rw [List.length_nil,Nat.add_comm 1 n,Function.iterate_succ_apply]
    simp only [advance,cmd,top,move,List.head?_nil,keep,restore]
    have h : initialStack M [] = fun _ => [] := by funext i; simp [initialStack]
    rw [h]
    rfl
  | cons b y ih =>
    have h : bump (mark T j) (fun i => if T.mark i then
        false :: (heads (mark T j) i).toList else []) = mark T (j+1) := by
      funext i
      cases hi : T.mark i <;> simp only [bump,heads,mark,hi,restore,List.replicate_succ,if_true,Bool.false_eq_true,if_false,List.cons_append]
      rfl
    have he : bump (initialStack M []) (fun _ => []) = initialStack M [] := by
      funext i; simp [bump, initialStack]
    rw [List.length_cons,show y.length+1+1+n=(y.length+1+n).succ by omega,Function.iterate_succ_apply]
    simp only [advance,cmd,top,List.head?_cons,move,h,he,keep,List.reverse_cons,List.append_assoc,
      List.cons_append,restore, show j+(y.length+1)=j+1+y.length by omega]
    exact ih (b::x) (j+1)

private theorem start_sim (x : W) (n : ℕ) :
    ((advance M T k)^[x.length+1+(x.length+1+(f x.length+(1+(k+1+n))))]
      (.inl false,(x,[],initialStack M [],mark T 0),[])).2.2 =
    1 :: List.replicate (k + (M.execute (f x.length) (x,0,0)).2.2.length) 0 := by
  rw [read_input,List.append_nil,Nat.zero_add]
  have hr : x.reverse.length = x.length := List.length_reverse
  rw [← hr,reverse_input,List.reverse_reverse,List.append_nil,hr]
  let m := f x.length
  have hv (i : M.Stack) : Tail (decide (i.val = 1 ∨ i.val = 2)) m
      (M.load m (x,0,0) i) (initialStack M x i) := by
    have he : lowBits m 0 = List.replicate m false := by
      simp [lowBits,LinearTest.Flat.bits,List.ofFn_const]
    by_cases h0 : i.val = 0
    · simp [Tail,Machine.load,initialStack,h0]
    by_cases h1 : i.val = 1
    · simp [Tail,Machine.load,initialStack,h0,h1,he]
    by_cases h2 : i.val = 2
    · simp [Tail,Machine.load,initialStack,h0,h1,h2,he]
    simp [Tail,Machine.load,initialStack,h0,h1,h2]
  exact sim M T k m n T.start (initialStack M x) (mark T x.length)
    (M.start m (x,0,0)) (T.init _) hv


/-! Encode the finite controls and stack names with ordinary Fin indices.
The first three physical stacks have the required PolyStack interface. -/

private abbrev Extra := Unit ⊕ M.Stack ⊕ T.I

private def ix (i : Extra M T) : Fin (Fintype.card (Extra M T)+3) :=
  ⟨(Fintype.equivFin _ i).val + 3, by have := (Fintype.equivFin _ i).isLt; omega⟩

private def unpack {A : Type} (s : Fin (Fintype.card (Extra M T)+3) → A) : Bank M T A :=
  (s 0, s (ix M T (.inl ())),fun i => s (ix M T (.inr (.inl i))),
        fun i => s (ix M T (.inr (.inr i))))

private def pack (s : Bank M T W) (i : Fin (Fintype.card (Extra M T)+3)) : W :=
  if h : i.val < 3 then s.1 else
    Sum.elim (fun _ => s.2.1) (Sum.elim s.2.2.1 s.2.2.2)
      ((Fintype.equivFin (Extra M T)).symm ⟨i.val-3,by omega⟩)

private theorem pack_zero (s : Bank M T W) : pack M T s 0 = s.1 := rfl

private theorem pack_ix (s : Bank M T W) (i : Extra M T) : pack M T s (ix M T i) =
    Sum.elim (fun _ => s.2.1) (Sum.elim s.2.2.1 s.2.2.2) i := by
  rw [pack,dif_neg (by simp [ix])]
  have h : (⟨(ix M T i).val-3,by unfold ix; rw [Nat.add_sub_cancel]; exact (Fintype.equivFin _ i).isLt⟩ : Fin (Fintype.card (Extra M T))) =
      Fintype.equivFin (Extra M T) i := Fin.ext (by simp [ix])
  rw [h, Equiv.symm_apply_apply]

private theorem unpack_move (s : Fin (Fintype.card (Extra M T)+3) → W) (p : Bank M T W) :
    unpack M T (bump s (pack M T p)) = move M T (unpack M T s) p := by
  simp only [unpack,bump,pack_zero,pack_ix,Sum.elim_inl,Sum.elim_inr,move]
  rfl

private theorem pack_le (a : State M T k) (ha : Valid M T k a) (i) :
    (pack M T a.2.1 i).length ≤ 2 := by
  unfold pack
  split
  · exact ha.1
  · generalize (Fintype.equivFin (Extra M T)).symm _ = e
    rcases e with (_|i|i)
    · exact ha.2.1
    · exact ha.2.2.1 i
    · exact ha.2.2.2.1 i

private def enc := Fintype.equivFin (Control M T k)

private def counter : Machine where
  work := Fintype.card (Extra M T)
  states := Fintype.card (Control M T k)
  alphabet := 2
  initial := enc M T k (.inl false)
  table r :=
    let a := cmd M T k ((enc M T k).symm r.1) (unpack M T r.2)
    (enc M T k a.1,pack M T a.2.1,a.2.2)
  push_bound _ _ := pack_le M T k _ (valid _ _ _ _ _) _
  emit_bound _ := (valid M T k _ _).2.2.2.2

private def readState (c : (counter M T k).Config) : State M T k :=
  ((enc M T k).symm c.1, unpack M T c.2.1, c.2.2)

private theorem readState_step (c : (counter M T k).Config) :
    readState M T k ((counter M T k).step c) = advance M T k (readState M T k c) := by
  simp only [readState,Machine.step,Machine.see,counter,advance,Equiv.symm_apply_apply]
  rw [show ∀ s p, unpack M T (fun i => pack M T p i ++ (s i : W).tail) =
      move M T (unpack M T s) p from unpack_move M T]
  rfl

private theorem readState_start (x : W) (n : ℕ) :
    readState M T k ((counter M T k).start n (x,0,0)) =
       (.inl false,(x,[],initialStack M [],mark T 0),[]) := by
  have he (i : Extra M T) :
      (counter M T k).load n (x,0,0) (ix M T i) = [] := by
    have hi : (ix M T i).val ≥ 3 := by simp [ix]
    simp only [Machine.load,if_neg (show (ix M T i).val ≠ 0 by omega),
      if_neg (show (ix M T i).val ≠ 1 by omega),if_neg (show (ix M T i).val ≠ 2 by omega)]
  have hx : (counter M T k).load n (x,0,0) 0 = x := rfl
  have hq : (counter M T k).initial = enc M T k (.inl false) := rfl
  simp only [readState,Machine.start,hq,Equiv.symm_apply_apply,unpack,he,hx,initialStack,mark]
  simp
  constructor <;> funext i <;> simp [initialStack,mark]

private theorem readState_iter (x : W) (n : ℕ) :
    readState M T k ((counter M T k).execute n (x,0,0)) =
    (advance M T k)^[n] (.inl false,(x,[],initialStack M [],mark T 0),[]) := by
  have h : Function.Semiconj (readState M T k) (counter M T k).step (advance M T k) :=
    readState_step M T k
  unfold Machine.execute
  rw [h.iterate_right n, readState_start]

private theorem decode (j : ℕ) :
    stackNumber (((1 : Fin 2) :: List.replicate j 0).reverse.map Fin.val) = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : ((1 : Fin 2) :: List.replicate (j+1) 0).reverse =
        0 :: ((1 : Fin 2) :: List.replicate j 0).reverse := by
      rw [List.replicate_add]
      simp
    rw [h,List.map_cons,stackNumber,List.foldr_cons]
    change 0+2*stackNumber _ = 2^(j+1)
    rw [ih,Nat.zero_add,pow_succ,Nat.mul_comm]

private theorem fits (C D n : ℕ) :
    n+1+(n+1+(C*(n+1)^D+(1+(k+1)))) ≤ (C+k+4)*(n+1)^(D+1) := by
  have hx : n+1 ≤ (n+1)^(D+1) := Nat.le_pow (by omega)
  have hy := Nat.pow_le_pow_right (show 0 < n+1 by omega) (show D ≤ D+1 by omega)
  have hz := Nat.mul_le_mul_left C hy
  have hw : k ≤ k*(n+1)^(D+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul,Nat.add_mul]
  omega

private theorem count_correct (C D : ℕ) (x : W) :
    stackNumber ((counter M (clock C D) k).run (C+k+4) (D+1) x 0 0) =
      2 ^ ((M.run C D x 0 0).length+k) := by
  let T := clock C D
  let n := budget (C+k+4) (D+1) x
  let t := x.length+1+(x.length+1+(C*(x.length+1)^D+(1+(k+1))))
  have ht : t ≤ n := fits k _ _ _
  have he : n = x.length+1+(x.length+1+(C*(x.length+1)^D+(1+(k+1+(n-t))))) := by
    unfold t at *
    omega
  have hout : ((counter M T k).execute n (x,0,0)).2.2 =
      (1 : Fin 2) :: List.replicate (k + (M.execute (budget C D x) (x,0,0)).2.2.length) (0 : Fin 2) := by
    change (readState M T k ((counter M T k).execute n (x,0,0))).2.2 = _
    rw [readState_iter,he]
    exact start_sim M T k x (n-t)
  change stackNumber (((counter M T k).execute n (x,0,0)).2.2.reverse.map Fin.val) = _
  rw [hout]
  change stackNumber (((1 : Fin 2) :: List.replicate (k + (M.execute (budget C D x) (x,0,0)).2.2.length) 0).reverse.map Fin.val) = _
  rw [decode,Machine.run,Machine.output,List.length_map,List.length_reverse,Nat.add_comm k]

/-- From a machine computing the length t(x) in unary obtain, for any
fixed k, a machine computing 2^(t(x)+k) in low-bit-first binary.
The extra timer terminates the source simulation at its exact budget,
even if the source would have emitted more with additional fuel. -/
theorem pow_two_of_length {t : PZK.Word → ℕ}
    (h : ∃ f, Computes f ∧ ∀ x, (f x 0 0).length = t x) (k : ℕ) :
    ∃ f, Computes f ∧ ∀ x, stackNumber (f x 0 0) = 2^(t x+k) := by
  obtain ⟨f,⟨N,C,D,hN⟩,hf⟩ := h
  refine ⟨(counter N (clock C D) k).run (C+k+4) (D+1),
    ⟨_,_,_,fun _ _ _ => rfl⟩,fun x => ?_⟩
  rw [count_correct,hN,hf]

end
end PZK.CountAccess

namespace PZK.CountAccess
open LinearTest LinearTest.PolyStack

/-- The two cardinality accessors can be synthesized from the tape clock
for a family with one name per tape and four labels per tape. -/
structure Access (F : Family) : Prop where
  tape : ∃ f, Computes f ∧ ∀ x, (f x 0 0).length = (F x).tape
  draw : ∃ f, Computes f ∧ ∀ x r,
    stackNumber (f x r 0) = ((F x).draw (fun i => Flat.bits r i.val)).val
  arity : ∃ f, Computes f ∧ ∀ x (r : Fin (F x).rows),
    (f x r.val 0).length = (F x).arity r
  port : ∃ f, Computes f ∧ ∀ x (r : Fin (F x).rows) (i : Fin ((F x).arity r)),
    stackNumber (f x r.val i.val) = ((F x).port r i).val
  rhs : ∃ f, Computes f ∧ ∀ x (r : Fin (F x).rows),
    ((f x r.val 0).length == 1) = (F x).rhs r

theorem uniform_of_power {F : Family} (h : Access F)
    (hr : ∀ x, (F x).rows = 2^(F x).tape)
    (hv : ∀ x, (F x).vars = 4*2^(F x).tape) : Uniform F := by
  obtain ⟨r,hrm,hre⟩ := pow_two_of_length h.tape 0
  obtain ⟨v,hvm,hve⟩ := pow_two_of_length h.tape 2
  refine ⟨⟨r,hrm,fun x => ?_⟩,⟨v,hvm,fun x => ?_⟩,h.tape,h.draw,h.arity,h.port,h.rhs⟩
  · rw [hre,hr,Nat.add_zero]
  · rw [hve,hv,pow_add,Nat.mul_comm]; rfl

theorem of_uniform {F : Family} (h : Uniform F) : Access F :=
  ⟨h.tape,h.draw,h.arity,h.port,h.rhs⟩

end PZK.CountAccess

namespace PZK.CountAccess
open PZK.Input.Index

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem typed_uniform (P : Parameters) (c : Nat.Partrec.Code)
    (h : Access (P.typed c).family) : Uniform (P.typed c).family :=
  uniform_of_power h (fun _ => rfl) (fun _ => rfl)

theorem typed_uniform_iff (P : Parameters) (c : Nat.Partrec.Code) :
    Uniform (P.typed c).family ↔ Access (P.typed c).family :=
  ⟨of_uniform,typed_uniform P c⟩

end PZK.CountAccess
