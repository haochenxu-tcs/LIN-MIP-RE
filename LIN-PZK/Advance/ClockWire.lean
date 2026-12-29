import Recovery.TimeEager

/-! Closure properties of uniform fixed-alphabet scan programs.
The index set X may contain arbitrary semantic data. The only input
available to a program is the specified tape at each index. -/
namespace LinearTest.Time.Clock

structure Source (X A : Type) where
  len : X → ℕ
  input : ∀ x, Bus A (len x)
  pos : ∀ x, 0 < len x

variable {X A B C D : Type} {s : Source X A}

def Wired (s : Source X A) (f : ∀ x, Bus B (s.len x)) : Prop :=
  ∃ p : Program A B, ∀ x i, p.eval _ (s.input x) i = f x i

namespace Wired

theorem start [Finite A] (s : Source X A) : Wired s s.input :=
  ⟨.table id,fun _ _ => rfl⟩

theorem congr {f g : ∀ x, Bus B (s.len x)} (h : Wired s f) (e : ∀ x i, f x i = g x i) :
    Wired s g := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x i => (hp x i).trans (e x i)⟩

theorem run {f : ∀ x, Bus B (s.len x)} (h : Wired s f) (q : Program B C) :
    Wired s (fun x => q.eval _ (f x)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.seq q,fun x i => ?_⟩
  rw [Program.eval,funext (hp x)]

theorem map [Finite B] [Finite C] {f : ∀ x, Bus B (s.len x)} (h : Wired s f) (q : B → C) :
    Wired s (fun x i => q (f x i)) :=
  h.run (.table q)

theorem both {f : ∀ x, Bus B (s.len x)} {g : ∀ x, Bus C (s.len x)}
    (hf : Wired s f) (hg : Wired s g) : Wired s (fun x i => (f x i,g x i)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p.both q,fun x i => Prod.ext (hp x i) (hq x i)⟩

theorem zipWith [Finite B] [Finite C] [Finite D] {f : ∀ x, Bus B (s.len x)}
    {g : ∀ x, Bus C (s.len x)} (hf : Wired s f) (hg : Wired s g) (q : B → C → D) :
    Wired s (fun x i => q (f x i) (g x i)) :=
  (hf.both hg).map fun u => q u.1 u.2

private def keep : Option B → B → Option B
  | none, b => some b
  | some a, _ => some a

private theorem hold (a : B) {m : ℕ} (f : Bus B m) : fold keep m (some a) f = some a := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih (drop f)

theorem first [Finite B] [Inhabited B] {f : ∀ x, Bus B (s.len x)} (h : Wired s f) :
    Wired s (fun x _ => f x ⟨0,s.pos x⟩) := by
  letI := Fintype.ofFinite B
  apply ((h.run (.report none keep)).map (fun v => v.getD default)).congr
  intro x i
  have h0 (m : ℕ) (hm : 0 < m) (g : Bus B m) :
      (fold keep m none g).getD default = g ⟨0,hm⟩ := by
    cases m with
    | zero => cases hm
    | succ n => rw [fold,keep,hold];rfl
  exact h0 _ _ _

theorem all [Finite A] [Finite B] [Inhabited B] [Fintype C]
    {f : C → ∀ x, Bus B (s.len x)} (h : ∀ j, Wired s (f j)) :
    Wired s (fun x i j => f j x i) := by
  classical
  have aux (u : Finset C) : Wired s (fun x i j => if j ∈ u then f j x i else default) := by
    induction u using Finset.induction_on with
    | empty =>
      apply ((start s).map (fun _ (_ : C) => (default : B))).congr
      intros;funext j;simp
    | @insert a u _ ih =>
      apply (ih.zipWith (h a) fun r v j => if j = a then v else r j).congr
      intros;funext j;by_cases hj : j = a <;> simp [hj]
  exact (aux Finset.univ).congr (by intros; funext j; simp)

theorem switch [Finite B] [Inhabited B] [Finite A] [Fintype C]
    {f : C → ∀ x, Bus B (s.len x)} (h : ∀ j, Wired s (f j))
    {key : ∀ x, Bus C (s.len x)} (hk : Wired s key) :
    Wired s (fun x i => f (key x i) x i) :=
  (all h).zipWith hk fun g j => g j

theorem execute {f : ∀ x, Bus B (s.len x)} (h : Wired s f) :
    ∃ p : Program A B, ∀ x, let y := p.execute _ (s.input x)
      Program.contents y.1 = f x ∧ y.2 ≤ p.coeff * (s.len x+1)^p.degree := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun x => ?_⟩
  simp only [Program.execute_spec,Program.buffer_eq]
  exact ⟨funext (hp x),p.polynomial _⟩

end Wired
end LinearTest.Time.Clock
