import Advance.ClockExt

/-! Combine independent coin tracks, one branch switch and the arithmetic
column generator. No test over a variable length word is a primitive. -/
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
namespace LinearTest.Time.Clock
open Parity

variable {m t k L : ℕ} {I : Type} [Fintype I]
  {X A : Type} [Finite A] (s : Source X A)

abbrev Outer (m t k : ℕ) :=
  fork (Equiv.refl (Bits (Draw.length m))) (Equiv.refl (Bits (m+(m+Draw.suffix t k))))

def joinRest (u : RestCtl t k × Bus (Bool × Bool) m) : Draw.Parameters m t :=
  (fun i => (u.2 i).1,fun i => (u.2 i).2,u.1.2.2.1)

def restSelection (v : Bits t → Test I) (k L : ℕ) (c : RestCtl t k)
    (z : Encode.Box (I ⊕ Cell) k L) :=
  Runtime.pack k L (if c.1 then Encode.translate Sum.inl (v c.2.1) else Encode.unbox z)

def trip (name : Draw.Gamma → I) (v : Bits t → Test I)
    (hv : ∀ z, Test.Bounded k L (v z))
    (f : Draw.Parameters m t → Bits k → Runtime.Arithmetic I m k L)
    (p : Bool) (a : Bits (Draw.length m)) (u : RestCtl t k × Bus (Bool × Bool) m) :
    Runtime.Native I m k L :=
  if p then
    let y := External.execute name m a
    (.inl y.1,y.2)
  else
    if u.1.1 then (.inr (.inl (Encode.enclose _ (hv u.1.2.1))),0)
    else
      let y := f (joinRest u) u.1.2.2.2
      (.inr (.inr y.1), y.2)

omit [Fintype I] in
theorem trip_selection (hm : 0 < m) (name : Draw.Gamma → I) (v : Bits t → Test I)
    (hv : ∀ z, Test.Bounded k L (v z))
    (f : Draw.Parameters m t → Bits k → Runtime.Arithmetic I m k L)
    (p : Bool) (a : Bits (Draw.length m)) (u : RestCtl t k × Bus (Bool × Bool) m) (i : Fin m) :
    Runtime.pack k L (Runtime.showAt hm i.val (trip name v hv f p a u)) =
      if p then Runtime.pack k L (External.showAt i.val (External.execute name m a).1)
      else restSelection v k L u.1 ((f (joinRest u) u.1.2.2.2).1 i) := by
  unfold trip restSelection
  split
  · rfl
  · split
    · simp only [Runtime.showAt,Encode.unbox_enclose]
    · simp only [Runtime.showAt,dif_pos i.isLt]

omit [Fintype I] in
theorem build_selection (hm : 0 < m) (name : Draw.Gamma → I) (v : Bits t → Test I)
    (hv : ∀ z, Test.Bounded k L (v z))
    (f : Draw.Parameters m t → Bits k → Runtime.Arithmetic I m k L)
    (z : Bits (Runtime.width m t k)) (i : Fin m) :
    let w := Outer m t k z
    let u := rest m t k w.2.2
    Runtime.pack k L (Runtime.showAt hm i.val (Runtime.build name v hv f z)) =
      if w.1 then Runtime.pack k L (External.showAt i.val (External.execute name m w.2.1).1)
      else restSelection v k L u.1 ((f (joinRest u) u.1.2.2.2).1 i) := by
  let w := Outer m t k z
  exact trip_selection hm name v hv f w.1 w.2.1 (rest m t k w.2.2) i

theorem build_wire (name : Draw.Gamma → I) (v : Bits t → Test I)
    (hv : ∀ z, Test.Bounded k L (v z))
    (f : ∀ x, Draw.Parameters (s.len x) t → Bits k → Runtime.Arithmetic I (s.len x) k L)
    (hf : ∀ u : ∀ x, RestCtl t k × Bus (Bool × Bool) (s.len x),
      Wired s (fun x i => ((u x).1,(u x).2 i)) →
      Wired s (fun x => (f x (joinRest (u x)) (u x).1.2.2.2).1))
    (z : ∀ x, Bits (Runtime.width (s.len x) t k))
    (h : Wired s (fun x i => ((route _ t k (z x)).1,(route _ t k (z x)).2 i))) :
    Wired s (fun x i =>
      Runtime.pack k L (Runtime.showAt (s.pos x) i.val (Runtime.build name v hv (f x) (z x)))) := by
  letI := Encode.finite_box (I ⊕ Cell) k L
  let w := fun x => Outer _ t k (z x)
  let u := fun x => rest _ t k (w x).2.2
  have hh : Wired s (fun x i => ((u x).1,(u x).2 i)) := h.map (fun a => (a.1.2.2,a.2.2))
  have he := ext_wire s name k L (fun x => (w x).2.1) (h.map fun a => (a.1.2.1,a.2.1))
  have hr := (hh.map Prod.fst).zipWith (hf u hh) (restSelection v k L)
  apply ((h.map (fun a => a.1.1)).zipWith (he.both hr)
    (fun b pair => if b then pair.1 else pair.2)).congr
  intro x i
  exact (build_selection (s.pos x) name v hv (f x) (z x) i).symm

end LinearTest.Time.Clock
