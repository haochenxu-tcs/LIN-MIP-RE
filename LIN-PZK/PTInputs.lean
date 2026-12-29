import PTCore

/-! A derivation observes only the input word and its explicitly declared
arguments. In particular the prefix instruction has no access to future
entries of the table being constructed. -/
namespace Fast.PT
open LinearTest
set_option maxHeartbeats 650000
set_option Elab.async false

private def Agree (e : Env) (x y : e.X) : Prop :=
  ∀ {B : Type} (g : e.X → B), e.input g → g x = g y

private theorem of_same {X A B : Type} {g : X → A} {f : X → B} {x y : X}
    (h : SameArg g f) (hf : f x = f y) : g x = g y :=
  eq_of_heq (((h x).trans (heq_of_eq hf)).trans (h y).symm)

private theorem Agree.idx {e : Env} {x y : e.X} (h : Agree e x y)
    (n : e.X → ℕ) {i : Fin (n x)} {j : Fin (n y)} (he : i.val = j.val) :
    Agree (e.idx n) ⟨x,i⟩ ⟨y,j⟩ := by
  intro B g hg
  rcases hg with ⟨f,hf,rfl⟩ | hg
  · exact h f hf
  · exact of_same hg he

private theorem Agree.cut {e : Env} {x y : e.X} (h : Agree e x y)
    {p : e.X → Prop} (hx : p x) (hy : p y) :
    Agree (e.restrict p) ⟨x,hx⟩ ⟨y,hy⟩ := by
  rintro B g ⟨f,hf,rfl⟩
  exact h f hf

private theorem Agree.extend {e : Env} {x y : e.X} (h : Agree e x y)
    {A : Type} (f : e.X → A) (hf : f x = f y) : Agree (e.extend f) x y := by
  intro B g hg
  rcases hg with hg | hg
  · exact h g hg
  · exact of_same hg hf

private theorem equalLists {A : Type} {n m : ℕ} {f : Fin n → A} {g : Fin m → A}
    (h : n = m) (p : ∀ i j, i.val = j.val → f i = g j) :
    List.ofFn f = List.ofFn g := by
  subst m
  exact List.ofFn_inj.mpr (funext fun i => p i i rfl)

private theorem columnsEq {A B : Type} (p : Time.Program A B) {n m : ℕ}
    {f : Fin n → A} {g : Fin m → A} (h : List.ofFn f = List.ofFn g) :
    List.ofFn (p.eval n f) = List.ofFn (p.eval m g) := by
  have he := congrArg List.length h
  simp only [List.length_ofFn] at he
  subst m
  rw [List.ofFn_inj.mp h]

private theorem iff_dec {a b : Prop} [Decidable a] [Decidable b] (h : decide a = decide b) :
    a ↔ b := by
  simpa only [decide_eq_true_eq] using (congrArg (· = true) h |>.to_iff)

private theorem greatestEq {a b : ℕ → Prop} [DecidablePred a] [DecidablePred b]
    {n m : ℕ} (he : n = m) (h : ∀ i ≤ n, decide (a i) = decide (b i)) :
    Nat.findGreatest a n = Nat.findGreatest b m := by
  subst m
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := iff_dec (h (n+1) le_rfl)
    rw [Nat.findGreatest,Nat.findGreatest,ih (fun i hi => h i (by omega))]
    by_cases ha : a (n+1)
    · rw [if_pos ha,if_pos (hp.mp ha)]
    · rw [if_neg ha,if_neg (mt hp.mpr ha)]

/-- At index k it suffices to compare the two length-k lists of earlier
entries. Strong induction supplies each individual equality. -/
private theorem pastEq {e : Env} {I : Type} {x y : e.X} (n : e.X → ℕ)
    (v : ∀ x, Fin (n x) → I → ℕ) (hn : n x = n y)
    (h : Agree e x y)
    (step : ∀ (i : Fin (n x)) (j : Fin (n y)),
      Agree (e.past n v) ⟨x,i⟩ ⟨y,j⟩ → v x i = v y j) :
    List.ofFn (v x) = List.ofFn (v y) := by
  suffices ∀ k : ℕ, ∀ (i : Fin (n x)) (j : Fin (n y)),
      i.val = k → i.val = j.val → v x i = v y j from
    equalLists hn (fun i j he => this _ i j rfl he)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i j hk hj
    let past := fun y : (e.idx n).X =>
      List.ofFn (fun t : Fin y.2.val => v y.1 (Fin.castLE y.2.isLt.le t))
    refine step i j (Agree.extend (e:=e.idx n) (x:=⟨x,i⟩) (y:=⟨y,j⟩)
      (h.idx n hj) past ?_)
    dsimp only [past]
    apply equalLists hj
    intro u w hu
    exact ih u.val (u.isLt.trans_eq hk) _ _ rfl hu

private theorem constantOn {e : Env} {A : Type} {f : e.X → A}
    (h : PT e f) {x y : e.X} (hw : e.word x = e.word y) (hi : Agree e x y) :
    f x = f y := by
  induction h with
  | arg h => exact hi _ h
  | const => rfl
  | pull h p w a ih =>
    exact ih ((w _).trans (hw.trans (w _).symm)) (fun g hg => hi _ (a g hg))
  | stack => simp only [hw]
  | binary _ ih => exact congrArg (fun l => (BitVec.ofBoolListLE l).toNat) (ih hw hi)
  | num _ ih | len _ ih | table _ _ ih | get _ _ ih | sum _ ih
  | bitsList _ ih | unpairL _ ih | unpairR _ ih | countTrue _ ih | findBool _ ih =>
    simp only [ih hw hi]
  | pair _ _ ih ik | add _ _ ih ik | mul _ _ ih ik | mod _ _ ih ik
  | div _ _ ih ik | sub _ _ ih ik | lt _ _ ih ik | eq _ _ ih ik
  | testBit _ _ ih ik | pow _ _ _ ih ik | equal _ _ ih ik | pairNat _ _ ih ik =>
    simp only [ih hw hi,ik hw hi]
  | atFin _ _ _ ih ik => simp only [ih hw hi,ik hw hi]
  | tuple _ ih => exact funext fun i => ih i hw hi
  | select _ _ _ ih il ir | resample _ _ _ ih il ir =>
    simp only [ih hw hi,il hw hi,ir hw hi]
  | @split e A p _ f _ _ _ ih it ie =>
    have hh := iff_dec (ih hw hi)
    by_cases hx : p x
    · exact it (x:=⟨x,hx⟩) (y:=⟨y,hh.mp hx⟩) hw (hi.cut (p:=p) hx (hh.mp hx))
    · exact ie (x:=⟨x,hx⟩) (y:=⟨y,mt hh.mpr hx⟩) hw
        (hi.cut (p:=fun x => ¬p x) hx (mt hh.mpr hx))
  | @casesOnKey e A I _ f k _ _ ih ik =>
    exact ik (k x) (x:=⟨x,rfl⟩) (y:=⟨y,(ih hw hi).symm⟩) hw
      (hi.cut (p:=fun t => k t = k x) rfl (ih hw hi).symm)
  | tabulate n _ _ _ il ik =>
    exact equalLists (il hw hi) (fun i j hij => ik (x:=⟨x,i⟩) (y:=⟨y,j⟩) hw (hi.idx n hij))
  | columns p _ ih => exact columnsEq p (ih hw hi)
  | «prefix» n _ _ _ _ il ik =>
    exact pastEq n _ (il hw hi) hi (fun i j h => ik (x:=⟨x,i⟩) (y:=⟨y,j⟩) hw h)
  | @greatest e n p _ _ _ _ il ik =>
    apply greatestEq (il hw hi)
    intro i hi'
    have hi₁ : i < n x + 1 := Nat.lt_succ_of_le hi'
    have hi₂ := hi₁
    rw [il hw hi] at hi₂
    exact ik (x:=⟨x,⟨i,hi₁⟩⟩) (y:=⟨y,⟨i,hi₂⟩⟩) hw
      (hi.idx (fun x => n x+1) (i:=⟨i,hi₁⟩) (j:=⟨i,hi₂⟩) rfl)
  | @sumRange e n f _ _ _ il ik =>
    refine Finset.sum_congr (congrArg Finset.range (il hw hi)) ?_
    intro i hi'
    have hi₂ := Finset.mem_range.mp hi'
    have hi₁ := hi₂
    rw [← il hw hi] at hi₁
    exact ik (x:=⟨x,⟨i,hi₁⟩⟩) (y:=⟨y,⟨i,hi₂⟩⟩) hw
      (hi.idx n (i:=⟨i,hi₁⟩) (j:=⟨i,hi₂⟩) rfl)

/-- Equal words and equal declared inputs force equal outputs. -/
theorem determined {e : Env} {A : Type} {f : e.X → A}
    (h : PT e f) {x y : e.X} (hw : e.word x = e.word y)
    (hi : ∀ {B : Type} (g : e.X → B), e.input g → g x = g y) :
    f x = f y :=
  constantOn h hw hi

end Fast.PT
