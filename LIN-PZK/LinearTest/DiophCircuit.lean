import LinearTest.DiophBound

/-!
# Natural-number circuits for arbitrary Diophantine sets

An integer expression is recorded as a difference of two natural
expressions. Every subexpression has one wire, so repeated witness
variables and shared subexpressions agree automatically. Only finitely
many wires are read, even for an infinite original witness index type.
-/
namespace LinearTest.DPRM

variable {α β γ : Type}

def Gate.rename (r : α → β) : Gate α → Gate β
  | .lit i n => .lit (r i) n
  | .plus i j k => .plus (r i) (r j) (r k)
  | .times i j k => .times (r i) (r j) (r k)
  | .eq i j => .eq (r i) (r j)

theorem Gate.holds_rename (r : α → β) (v : β → ℕ) (g : Gate α) :
    Gate.Holds v (g.rename r) ↔ Gate.Holds (v ∘ r) g := by cases g <;> rfl

namespace Circuit

inductive Expr (ι : Type)
  | var (i : ι)
  | lit (n : ℕ)
  | add (a b : Expr ι)
  | mul (a b : Expr ι)

def value (x : α → ℕ) : Expr α → ℕ
  | .var i => x i
  | .lit n => n
  | .add a b => value x a + value x b
  | .mul a b => value x a * value x b

theorem difference {f : (α → ℕ) → ℤ} (h : IsPoly f) :
    ∃ a b : Expr α, ∀ x, f x = (value x a : ℤ) - (value x b : ℤ) := by
  induction h with
  | proj i => exact ⟨.var i,.lit 0,fun x => by simp [value]⟩
  | const z =>
    refine ⟨.lit z.toNat,.lit (-z).toNat,fun x => ?_⟩
    simp only [value]
    omega
  | sub _ _ ih jh =>
    obtain ⟨a,b,ha⟩ := ih
    obtain ⟨c,d,hc⟩ := jh
    refine ⟨.add a d,.add b c,fun x => ?_⟩
    simp only [value,ha,hc,Nat.cast_add]
    ring
  | mul _ _ ih jh =>
    obtain ⟨a,b,ha⟩ := ih
    obtain ⟨c,d,hc⟩ := jh
    refine ⟨.add (.mul a c) (.mul b d),.add (.mul a d) (.mul b c),fun x => ?_⟩
    simp only [value,ha,hc,Nat.cast_add,Nat.cast_mul]
    ring

abbrev Wire (α β : Type) := Expr (α ⊕ β)

def gates : Wire α β → List (Gate (α ⊕ Wire α β))
  | .var (.inl i) => [.eq (.inr (.var (.inl i))) (.inl i)]
  | .var (.inr _) => []
  | .lit n => [.lit (.inr (.lit n)) n]
  | .add a b => .plus (.inr a) (.inr b) (.inr (.add a b)) :: (gates a ++ gates b)
  | .mul a b => .times (.inr a) (.inr b) (.inr (.mul a b)) :: (gates a ++ gates b)

def Sat (x : α → ℕ) (l : List (Gate α)) : Prop := ∀ g ∈ l, Gate.Holds x g

theorem cons (x : α → ℕ) (g : Gate α) (l : List (Gate α)) :
    Sat x (g::l) ↔ Gate.Holds x g ∧ Sat x l := by simp [Sat]

theorem append (x : α → ℕ) (l m : List (Gate α)) :
    Sat x (l ++ m) ↔ Sat x l ∧ Sat x m := by simp [Sat,or_imp,forall_and]

theorem complete (v : α → ℕ) (w : β → ℕ) (a : Wire α β) :
    Sat (Sum.elim v (value (Sum.elim v w))) (gates a) := by
  induction a with
  | var i => cases i <;> simp [Sat,gates,Gate.Holds,value]
  | lit n => simp [Sat,gates,Gate.Holds,value]
  | add a b ih jh | mul a b ih jh =>
    rw [gates,cons,append]
    exact ⟨rfl,ih,jh⟩

theorem sound (v : α → ℕ) (w : Wire α β → ℕ) (a : Wire α β)
    (h : Sat (Sum.elim v w) (gates a)) :
    w a = value (Sum.elim v (fun i => w (.var (.inr i)))) a := by
  induction a with
  | var i =>
    cases i with
    | inl i => exact h _ List.mem_cons_self
    | inr i => rfl
  | lit n => exact h _ List.mem_cons_self
  | add a b ih jh | mul a b ih jh =>
    rw [gates,cons,append] at h
    rw [value,← ih h.2.1,← jh h.2.2]
    exact h.1

theorem unbounded {S : Set (α → ℕ)} (h : Dioph S) :
    ∃ (β : Type) (l : List (Gate (α ⊕ β))), ∀ v, S v ↔ ∃ w, Sat (Sum.elim v w) l := by
  obtain ⟨β,p,hp⟩ := h
  obtain ⟨a,b,hab⟩ := difference p.isPoly
  refine ⟨Wire α β,.eq (.inr a) (.inr b) :: (gates a ++ gates b),fun v => ?_⟩
  rw [hp]
  constructor
  · rintro ⟨w,hw⟩
    rw [hab,sub_eq_zero,Int.ofNat_inj] at hw
    refine ⟨value (Sum.elim v w),?_⟩
    rw [cons,append]
    exact ⟨hw,complete v w a,complete v w b⟩
  · rintro ⟨w,hw⟩
    rw [cons,append] at hw
    refine ⟨fun i => w (.var (.inr i)),?_⟩
    rw [hab,sub_eq_zero,Int.ofNat_inj,← sound v w a hw.2.1,← sound v w b hw.2.2]
    exact hw.1

def indices : Gate α → List α
  | .lit a _ => [a]
  | .eq a b => [a,b]
  | .plus a b c | .times a b c => [a,b,c]

theorem holds_congr {x y : α → ℕ} (g : Gate α) (h : ∀ i ∈ indices g, x i = y i) :
    Gate.Holds x g ↔ Gate.Holds y g := by
  cases g <;> simp only [indices,List.forall_mem_cons,List.forall_mem_nil,and_true] at h <;>
    simp_all only [Gate.Holds]

theorem rename_sat (v : α → ℕ) (r : β → γ) (w : γ → ℕ) (l : List (Gate (α ⊕ β))) :
    Sat (Sum.elim v w) (l.map (Gate.rename (Sum.map id r))) ↔ Sat (Sum.elim v (w ∘ r)) l := by
  have hh : Sum.elim v w ∘ Sum.map (id : α → α) r = Sum.elim v (w ∘ r) := by
    funext z
    cases z <;> rfl
  simp only [Sat,List.forall_mem_map,Gate.holds_rename,hh]

theorem restrict (l : List (Gate (α ⊕ β))) :
    ∃ (γ : Type) (_ : Fintype γ) (m : List (Gate (α ⊕ γ))),
      ∀ v, (∃ w, Sat (Sum.elim v w) l) ↔ ∃ w, Sat (Sum.elim v w) m := by
  classical
  let s := ((l.flatMap indices).filterMap Sum.getRight?).toFinset
  let r : β → Option s := fun i => if h : i ∈ s then some ⟨i,h⟩ else none
  refine ⟨Option s,inferInstance,l.map (Gate.rename (Sum.map id r)),fun v => ?_⟩
  constructor
  · rintro ⟨w,hw⟩
    let u : Option s → ℕ := fun a => a.elim 0 (fun i => w i.val)
    refine ⟨u,(rename_sat v r u l).mpr ?_⟩
    intro g hg
    refine (holds_congr g ?_).mp (hw g hg)
    rintro (a|i) hi
    · rfl
    have his : i ∈ s := List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨.inr i,List.mem_flatMap.mpr ⟨g,hg,hi⟩,rfl⟩)
    simp [u,r,his]
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ r,(rename_sat v r w l).mp hw⟩

end Circuit

theorem circuit {S : Set (α → ℕ)} (h : Dioph S) :
    ∃ (β : Type) (_ : Fintype β) (gs : List (Gate (α ⊕ β))),
      ∀ v, S v ↔ ∃ w : β → ℕ, ∀ g ∈ gs, Gate.Holds (Sum.elim v w) g := by
  obtain ⟨β,l,hl⟩ := Circuit.unbounded h
  obtain ⟨γ,inst,m,hm⟩ := Circuit.restrict l
  exact ⟨γ,inst,m,fun v => (hl v).trans (hm v)⟩

theorem circuit_fin {S : Set (α → ℕ)} (h : Dioph S) :
    ∃ (k : ℕ) (gs : List (Gate (α ⊕ Fin k))),
      ∀ v, S v ↔ ∃ w : Fin k → ℕ, ∀ g ∈ gs, Gate.Holds (Sum.elim v w) g := by
  obtain ⟨β,inst,l,hl⟩ := circuit h
  let e := Fintype.equivFin β
  refine ⟨Fintype.card β,l.map (Gate.rename (Sum.map id e)),fun v => ?_⟩
  rw [hl]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w ∘ e.symm,(Circuit.rename_sat v e _ l).mpr ?_⟩
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using (show Circuit.Sat _ _ from hw)
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ e,(Circuit.rename_sat v e w l).mp hw⟩

end LinearTest.DPRM
