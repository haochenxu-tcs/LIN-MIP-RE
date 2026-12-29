import Backend

/-! Sequential composition, branching, repetition and framing of
finite-control stack code. Costs count individual stack transitions. -/
noncomputable section
namespace Bridge
open Fast
open scoped Classical
set_option maxHeartbeats 700000
set_option Elab.async false

variable {I J H : Type} {e : Env}

theorem finiteOption (A : Type) [Finite A] : Finite (Option A) := by
  letI : Fintype A := Fintype.ofFinite A
  exact inferInstance
attribute [local instance] finiteOption

def stay (b : Option Bool) : Patch := ⟨b.toList,by cases b <;> decide +revert⟩
def pop : Patch := ⟨[],by decide⟩
def push (b : Bool) (h : Option Bool) : Patch :=
  ⟨b :: h.toList, by cases h <;> decide +revert⟩

@[simp] theorem stay_eq (w : Word) : (stay w.head?).val ++ w.tail = w := by
  cases w <;> rfl
@[simp] theorem push_eq (b : Bool) (w : Word) : (push b w.head?).val ++ w.tail = b :: w := by
  cases w <;> rfl
@[simp] theorem pop_eq (w : Word) : pop.val ++ w.tail = w.tail := rfl

@[simp] theorem bump_stay (s : I → Word) :
    bump s (stay ∘ heads s) = s := funext fun _ => stay_eq _

namespace Core
variable {C D : Core I} {n m : ℕ}

theorem Trace.trans {s t u} (h : C.Trace n s t) (k : C.Trace m t u) :
    C.Trace (n+m) s u := by
  induction h with
  | refl => simpa
  | cons q s h ih =>
    rw [Nat.succ_add]
    exact .cons q s (ih k)

theorem one (C : Core I) (q : C.Q) (s : I → Word) :
    C.Trace 1 (some q,s) (C.step q s) := .cons _ _ (.refl _)

def dest {A B : Type} (q : A → B) (d : Option B) : Option A → Option B :=
  fun k => k.elim d (some ∘ q)

theorem Trace.lift {D : Core J} (q : C.Q → D.Q) (d : Option D.Q)
    (F : (I → Word) → (J → Word))
    (step : ∀ a s, D.step (q a) (F s) = Prod.map (dest q d) F (C.step a s))
    {s t} (h : C.Trace n s t) :
    D.Trace n (Prod.map (dest q d) F s) (Prod.map (dest q d) F t) := by
  induction h with
  | refl => exact .refl _
  | cons a s h ih =>
    exact .cons (q a) (F s) (by rw [step]; exact ih)

def seq (C D : Core I) : Core I where
  Q := C.Q ⊕ D.Q
  start := .inl C.start
  tick q h := match q with
    | .inl a => Prod.map (dest Sum.inl (some (Sum.inr D.start : C.Q ⊕ D.Q))) id (C.tick a h)
    | .inr a => Prod.map (dest Sum.inr none) id (D.tick a h)

theorem Runs.seq {s t u} (h : C.Runs n s t) (k : D.Runs m t u) :
    (C.seq D).Runs (n+m) s u :=
  Trace.trans
    (Trace.lift (D:=C.seq D) Sum.inl (some (Sum.inr D.start)) id (fun _ _ => rfl) h)
    (Trace.lift (D:=C.seq D) Sum.inr none id (fun _ _ => rfl) k)

def check (p : (I → Option Bool) → Bool) (C D : Core I) : Core I where
  Q := Option (C.Q ⊕ D.Q)
  start := none
  tick q h := match q with
    | none => (some (some (if p h then .inl C.start else .inr D.start)),stay ∘ h)
    | some (.inl a) => Prod.map (dest (some ∘ Sum.inl) none) id (C.tick a h)
    | some (.inr a) => Prod.map (dest (some ∘ Sum.inr) none) id (D.tick a h)

theorem Runs.yes {p : (I → Option Bool) → Bool} {s t}
    (hp : p (heads s) = true) (h : C.Runs n s t) (D : Core I) :
    (check p C D).Runs (n+1) s t := by
  refine .cons _ _ ?_
  have he : (check p C D).step (check p C D).start s =
      (some (some (Sum.inl C.start : C.Q ⊕ D.Q)),s) := by simp only [step,check,hp,if_true,bump_stay]
  rw [he]
  exact Trace.lift (D:=check p C D) (some ∘ Sum.inl) none id (fun _ _ => rfl) h

theorem Runs.no {p : (I → Option Bool) → Bool} {s t}
    (hp : p (heads s) = false) (h : D.Runs n s t) (C : Core I) :
    (check p C D).Runs (n+1) s t := by
  refine .cons _ _ ?_
  have he : (check p C D).step (check p C D).start s =
      (some (some (Sum.inr D.start : C.Q ⊕ D.Q)),s) := by simp only [step,check,hp,Bool.false_eq_true,if_false,bump_stay]
  rw [he]
  exact Trace.lift (D:=check p C D) (some ∘ Sum.inr) none id (fun _ _ => rfl) h

def repeatWhile (p : (I → Option Bool) → Bool) (C : Core I) : Core I where
  Q := Option C.Q
  start := none
  tick q h := match q with
    | none => (if p h then some (some C.start) else none,stay ∘ h)
    | some a => Prod.map (dest some (some none)) id (C.tick a h)

theorem Runs.again {p : (I → Option Bool) → Bool} {s t}
    (hp : p (heads s) = true) (h : C.Runs n s t)
    {u} (k : (repeatWhile p C).Runs m t u) :
    (repeatWhile p C).Runs (n+m+1) s u := by
  refine .cons _ _ ?_
  have he : (repeatWhile p C).step (repeatWhile p C).start s =
      (some (some C.start),s) := by simp only [step,repeatWhile,hp,if_true,bump_stay]
  rw [he]
  exact Trace.trans
    (Trace.lift (D:=repeatWhile p C) some (some none) id (fun _ _ => rfl) h) k

theorem Runs.stop {p : (I → Option Bool) → Bool} {s}
    (hp : p (heads s) = false) (C : Core I) :
    (repeatWhile p C).Runs 1 s s := by
  refine .cons _ _ ?_
  simpa only [step,repeatWhile,hp,Bool.false_eq_true,if_false,bump_stay] using
    Trace.refl (C:=repeatWhile p C) (none,s)

def frame (ι : I ↪ J) (v : I → H) (r : J → H) : J → H :=
  fun j => if h : ∃ i, ι i = j then v h.choose else r j

@[simp] theorem frame_hit (ι : I ↪ J) (v : I → H) (r : J → H) (i : I) :
    frame ι v r (ι i) = v i := by
  have h : ∃ k, ι k = ι i := ⟨i,rfl⟩
  rw [frame,dif_pos h,ι.injective h.choose_spec]

theorem frame_miss (ι : I ↪ J) (v : I → H) (r : J → H) {j : J}
    (h : ∀ i, ι i ≠ j) : frame ι v r j = r j :=
  dif_neg (by rintro ⟨i,hi⟩; exact h i hi)

theorem frame_eq (ι : I ↪ J) {v : I → H} {r t : J → H}
    (h : ∀ i, t (ι i) = v i) (k : ∀ j, (∀ i, ι i ≠ j) → t j = r j) :
    frame ι v r = t := by
  funext j
  by_cases hj : ∃ i, ι i = j
  · obtain ⟨i,rfl⟩ := hj
    exact (frame_hit _ _ _ _).trans (h i).symm
  · rw [frame_miss _ _ _ (not_exists.mp hj),k _ (not_exists.mp hj)]

def rename (C : Core I) (ι : I ↪ J) : Core J where
  Q := C.Q
  start := C.start
  tick q h :=
    let t := C.tick q (h ∘ ι)
    (t.1,frame ι t.2 (stay ∘ h))

theorem Runs.rename {s t} {r u : J → Word} (h : C.Runs n s t) (ι : I ↪ J)
    (hin : ∀ i, r (ι i) = s i) (hout : ∀ i, u (ι i) = t i)
    (hr : ∀ j, (∀ i, ι i ≠ j) → u j = r j) :
    (C.rename ι).Runs n r u := by
  let F := fun v : I → Word => frame ι v r
  have hh : ∀ (q : C.Q) v, (C.rename ι).step (id q) (F v) =
      Prod.map (dest id none) F (C.step q v) := by
    intro q v
    have he : heads (F v) ∘ ι = heads v := by
      funext i
      simp [F,heads]
    have hd : ∀ x : Option C.Q, dest id none x = x := by rintro (_|_) <;> rfl
    change ((C.tick q (heads (F v) ∘ ι)).1,
      bump (F v) (frame ι (C.tick q (heads (F v) ∘ ι)).2 (stay ∘ heads (F v)))) =
        (dest id none (C.tick q (heads v)).1,F (bump v (C.tick q (heads v)).2))
    rw [he,hd]
    congr 1
    symm
    apply frame_eq
    · intro i
      simp [bump,F]
    · intro j hj
      simp only [bump,F,frame_miss ι _ _ hj,Function.comp_apply,heads,stay_eq]
  have ht := Trace.lift (C:=C) (D:=C.rename ι) id none F hh h
  have hs : F s = r := frame_eq ι hin (fun _ _ => rfl)
  have hu : F t = u := frame_eq ι hout hr
  change (C.rename ι).Trace n (some (C.rename ι).start,F s) (none,F t) at ht
  rwa [hs,hu] at ht

theorem Trace.growth {s t} (h : C.Trace n s t) (i : I) :
    (t.2 i).length ≤ (s.2 i).length + 2*n := by
  induction h with
  | refl => simp
  | cons q v h ih =>
    have hb := ((C.tick q (heads v)).2 i).property
    simp only [step,bump,List.length_append,List.length_tail] at ih
    dsimp only
    omega

end Core

namespace Can
variable {s t u : e.X → I → Word}

private theorem of_bound (H : Type) [Finite H] (C : Core (I ⊕ H))
    {n : e.X → ℕ} (hb : Small e n)
    (h : ∀ x, ∃ k ≤ n x, C.Runs k (Sum.elim (s x) (empty H)) (Sum.elim (t x) (empty H))) :
    Can e s t := by
  choose k hk he using h
  exact ⟨H,inferInstance,C,k,hb.below hk,he⟩

theorem length (h : Can e s t) (i : I) (hb : Small e (fun x => (s x i).length)) :
    Small e (fun x => (t x i).length) := by
  obtain ⟨H,_,C,n,hn,h⟩ := h
  exact (hb.add ((Small.const 2).mul hn)).below fun x => (h x).growth (.inl i)

theorem rename (h : Can e s t) (ι : I ↪ J) {r w : e.X → J → Word}
    (hin : ∀ x i, r x (ι i) = s x i) (hout : ∀ x i, w x (ι i) = t x i)
    (hr : ∀ x j, (∀ i, ι i ≠ j) → w x j = r x j) :
    Can e r w := by
  obtain ⟨H,hH,C,n,hn,h⟩ := h
  let f : I ⊕ H ↪ J ⊕ H :=
    ⟨Sum.map ι id, by rintro (i|i) (j|j) <;> simp [ι.injective.eq_iff]⟩
  refine ⟨H,hH,C.rename f,n,hn,fun x => Core.Runs.rename (h x) f ?_ ?_ ?_⟩
  · rintro (i|i)
    · exact hin x i
    · rfl
  · rintro (i|i)
    · exact hout x i
    · rfl
  · rintro (j|j) hj
    · exact hr x j fun i he => hj (.inl i) (congrArg Sum.inl he)
    · rfl

theorem directly (C : Core I) {n : e.X → ℕ} (hb : Small e n)
    (h : ∀ x, ∃ k ≤ n x, C.Runs k (s x) (t x)) : Can e s t := by
  let f : I ↪ I ⊕ Empty := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
  refine of_bound Empty (C.rename f) hb ?_
  intro x
  obtain ⟨k,hk,he⟩ := h x
  refine ⟨k,hk,he.rename f (fun _ => rfl) (fun _ => rfl) ?_⟩
  rintro (i|i) hi
  · exact (hi i rfl).elim
  · exact i.elim

theorem hide (H : Type) [Finite H]
    (h : Can e (fun x => Sum.elim (s x) (empty H))
      (fun x => Sum.elim (t x) (empty H))) : Can e s t := by
  obtain ⟨K,hK,C,n,hn,h⟩ := h
  let f := Equiv.sumAssoc I H K
  refine ⟨H ⊕ K,inferInstance,C.rename f.toEmbedding,n,hn,fun x =>
    Core.Runs.rename (h x) f.toEmbedding ?_ ?_ ?_⟩
  · rintro ((_|_)|_) <;> rfl
  · rintro ((_|_)|_) <;> rfl
  · exact fun i hi => (hi (f.symm i) (f.apply_symm_apply i)).elim

private def joinBank (I : Type) (f : H ↪ J) : I ⊕ H ↪ I ⊕ J :=
  ⟨Sum.map id f,by rintro (a|a) (b|b) <;> simp [f.injective.eq_iff]⟩

private theorem widen {n : ℕ} {s t : I → Word} {C : Core (I ⊕ H)}
    (h : C.Runs n (Sum.elim s (empty H)) (Sum.elim t (empty H))) (f : H ↪ J) :
    (C.rename (joinBank I f)).Runs n (Sum.elim s (empty J)) (Sum.elim t (empty J)) := by
  refine h.rename _ ?_ ?_ ?_
  · rintro (_|_) <;> rfl
  · rintro (_|_) <;> rfl
  · rintro (i|i) hi
    · exact (hi (.inl i) rfl).elim
    · rfl

theorem seq (h : Can e s t) (k : Can e t u) : Can e s u := by
  obtain ⟨H,_,C,n,hn,h⟩ := h
  obtain ⟨K,_,D,m,hm,k⟩ := k
  let l : H ↪ H ⊕ K := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
  let r : K ↪ H ⊕ K := ⟨Sum.inr,fun _ _ => Sum.inr.inj⟩
  exact ⟨H ⊕ K,inferInstance,_,_,hn.add hm,fun x =>
    (widen (h x) l).seq (widen (k x) r)⟩

theorem pull {d : Env} (h : Can e s t) (p : d.X → e.X)
    (hw : ∀ y, e.word (p y) = d.word y) :
    Can d (fun y => s (p y)) (fun y => t (p y)) := by
  obtain ⟨H,hH,C,n,⟨a,b,hn⟩,h⟩ := h
  exact ⟨H,hH,C,n ∘ p,⟨a,b,fun y => by rw [← hw y]; exact hn _⟩,fun y => h _⟩

theorem branch {p : e.X → Prop} [∀ x, Decidable (p x)] (g : (I → Option Bool) → Bool)
    (hp : ∀ x, g (heads (s x)) = decide (p x))
    (h : Can (e.restrict p) (fun y => s y.1) (fun y => t y.1))
    (k : Can (e.restrict (fun x => ¬p x)) (fun y => s y.1) (fun y => t y.1)) :
    Can e s t := by
  obtain ⟨H,_,C,n,⟨a,b,hn⟩,h⟩ := h
  obtain ⟨K,_,D,m,⟨c,d,hm⟩,k⟩ := k
  let l : H ↪ H ⊕ K := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
  let r : K ↪ H ⊕ K := ⟨Sum.inr,fun _ _ => Sum.inr.inj⟩
  let G : (I ⊕ (H ⊕ K) → Option Bool) → Bool := fun z => g (z ∘ Sum.inl)
  have h₁ : Small e (fun x => a * ((e.word x).length+1)^b) := ⟨a,b,fun _ => le_rfl⟩
  have h₂ : Small e (fun x => c * ((e.word x).length+1)^d) := ⟨c,d,fun _ => le_rfl⟩
  refine of_bound (H ⊕ K) (Core.check G (C.rename (joinBank I l)) (D.rename (joinBank I r)))
    ((h₁.add h₂).add (Small.const 1)) ?_
  intro x
  by_cases hx : p x
  · refine ⟨_,Nat.add_le_add_right ((hn ⟨x,hx⟩).trans (Nat.le_add_right _ _)) 1, ?_⟩
    exact Core.Runs.yes (p:=G) (s:=Sum.elim (s x) (empty (H ⊕ K))) ((hp x).trans (decide_eq_true hx)) (widen (h ⟨x,hx⟩) l) _
  · refine ⟨_,Nat.add_le_add_right ((hm ⟨x,hx⟩).trans (Nat.le_add_left _ _)) 1, ?_⟩
    exact Core.Runs.no (p:=G) (s:=Sum.elim (s x) (empty (H ⊕ K))) ((hp x).trans (decide_eq_false hx)) (widen (k ⟨x,hx⟩) r) _

theorem iterate {n : e.X → ℕ} (hn : Small e n) (v : e.X → ℕ → I → Word)
    (p : (I → Option Bool) → Bool)
    (test : ∀ x i, i ≤ n x → p (heads (v x i)) = decide (i < n x))
    (step : Can (e.idx n) (fun y => v y.1 y.2.val) (fun y => v y.1 (y.2.val+1))) :
    Can e (fun x => v x 0) (fun x => v x (n x)) := by
  obtain ⟨H,_,C,T,⟨a,b,hT⟩,step⟩ := step
  let G : (I ⊕ H → Option Bool) → Bool := fun z => p (z ∘ Sum.inl)
  let B := fun x => a * ((e.word x).length+1)^b
  have hb : Small e B := ⟨a,b,fun _ => le_rfl⟩
  let u := fun x i => Sum.elim (v x i) (empty H)
  refine of_bound H (Core.repeatWhile G C)
    (((hb.add (Small.const 1)).mul hn).add (Small.const 1)) ?_
  intro x
  suffices ∀ k j, j+k = n x → ∃ t ≤ (B x+1)*k + 1,
      (Core.repeatWhile G C).Runs t (u x j) (u x (n x)) from this _ 0 (Nat.zero_add _)
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    subst j
    exact ⟨1,by simp,Core.Runs.stop (p:=G) (s:=u x (n x)) ((test x _ le_rfl).trans
      (decide_eq_false (Nat.lt_irrefl _))) C⟩
  | succ k ih =>
    intro j hj
    have hl : j < n x := by omega
    let y : (e.idx n).X := ⟨x,⟨j,hl⟩⟩
    obtain ⟨t,ht,h⟩ := ih (j+1) (by omega)
    have ht' : T y ≤ B x := hT y
    refine ⟨T y+t+1,by rw [Nat.mul_succ]; omega,?_⟩
    exact Core.Runs.again (p:=G) (s:=u x j) ((test _ _ hl.le).trans (decide_eq_true hl))
      (step y) h

private def clean (I H : Type) : Core (I ⊕ H) where
  Q := Unit
  start := ()
  tick _ a := (if ∃ i, (a (.inr i)).isSome then some () else none,
    Sum.elim (fun i => stay (a (.inl i))) (fun _ => pop))

private theorem clean_runs (v : I → Word) (r : H → Word) (n : ℕ)
    (hb : ∀ i, (r i).length ≤ n) :
    ∃ k ≤ n+1, (clean I H).Runs k (Sum.elim v r) (Sum.elim v (empty H)) := by
  have he (w : H → Word) : (clean I H).step () (Sum.elim v w) =
      (if ∃ i, (w i).head?.isSome then some () else none, Sum.elim v (fun i => (w i).tail)) := by
    apply Prod.ext
    · rfl
    · funext i
      rcases i with i|i
      · exact stay_eq _
      · rfl
  suffices ∀ m, m ≤ n → ∀ w : H → Word, (∀ i, (w i).length ≤ m) →
      ∃ k ≤ m+1, (clean I H).Runs k (Sum.elim v w) (Sum.elim v (empty H)) from
    this _ le_rfl _ hb
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm w hw
    by_cases h : ∃ i, (w i).head?.isSome = true
    · obtain ⟨i,hi⟩ := h
      have hp : 0 < m := by
        have h₁ := hw i
        cases h₂ : w i <;> simp [h₂] at hi h₁
        omega
      obtain ⟨k,hk,ht⟩ := ih (m-1) (by omega) (by omega) (fun i => (w i).tail) (fun i => by
        simp only [List.length_tail]; exact Nat.sub_le_sub_right (hw i) 1)
      refine ⟨k+1,by omega,.cons (C:=clean I H) () _ ?_⟩
      rw [he,if_pos (show ∃ j, (w j).head?.isSome = true from ⟨i,hi⟩)]
      exact ht
    · have hw' : (fun i => (w i).tail) = empty H := by
        funext i
        have hh := not_exists.mp h i
        cases hi : w i <;> simp [hi,empty] at *
      refine ⟨1,by omega,.cons (C:=clean I H) () _ ?_⟩
      rw [he,if_neg h,hw']
      exact .refl _

theorem hideDirty (H : Type) [Finite H] {r : e.X → H → Word}
    (h : Can e (fun x => Sum.elim (s x) (empty H)) (fun x => Sum.elim (t x) (r x))) :
    Can e s t := by
  refine hide H (h.seq ?_)
  obtain ⟨K,_,C,n,b,h⟩ := h
  apply directly (clean I H) (((Small.const 2).mul b).add (Small.const 1))
  intro x
  exact clean_runs (t x) (r x) _ (fun i => by
    have hh : (r x i).length ≤ 0 + 2*n x := (h x).growth (.inl (.inr i))
    simpa using hh)

theorem dirty [Finite H] (C : Core (I ⊕ H)) {n : e.X → ℕ} (hb : Small e n)
    (h : ∀ x, ∃ r : H → Word, C.Runs (n x) (Sum.elim (s x) (empty H)) (Sum.elim (t x) r)) :
    Can e s t := by
  choose r hr using h
  exact hideDirty H (r:=r) (directly C hb (fun x => ⟨_,le_rfl,hr x⟩))

end Can

theorem Realizes.small {s : e.X → I → Word} {f : e.X → Word} (h : Realizes e s f) :
    Small e (fun x => (f x).length) := Can.length h none (Small.const 0)

end Bridge
