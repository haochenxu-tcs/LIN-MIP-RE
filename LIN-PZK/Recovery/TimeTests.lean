import Recovery.TimeReflect
import Recovery.TimeOutput

/-! # The full conversion from bounded native tests to parity rows

The marker field and the branch coin are explicit. Reindexing the abstract
coin permutation keeps occurrences private to the right word. The only
varying input still to be supplied to this part of the verifier is the
bounded native test in column form, with its phase generator.
-/
noncomputable section
namespace LinearTest.Time.Encode
open Parity Names

variable {A I : Type} {n L b t : ℕ}

theorem unbox_bound (v : Box A n L) : Test.Bounded n L (unbox v) := by
  rcases v with a | l | ⟨u,v⟩
  · exact a.property
  · refine ⟨?_,?_⟩
    · rw [List.length_map];exact l.property
    · intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact q.1.property
  · exact ⟨u.property,v.property⟩

def separate (t k : ℕ) : Bits (t+k+1) ≃ Bool × Bits t × Bits k :=
  let e : Bits (t+k) ≃ Bits t × Bits k :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  (Fin.consEquiv (fun _ : Fin (t+k+1) => Bool)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) e)

variable (p : ℕ) [Fact p.Prime]

abbrev span (p t : ℕ) [Fact p.Prime] := t + slots p + 1

def orderTape (t : ℕ) : Bits (span p t) ≃ Bits (span p t) :=
  (ReflectWord.coin t (slots p)).trans (separate t (slots p)).symm

def ordered (b t : ℕ) : Fields (span p t) b ≃ Fields (span p t) b :=
  Equiv.prodCongr (orderTape p t) (Equiv.refl _)

def reflection (v : Bits t → Test I) (y : I) (z : Bits (span p t)) : List (Ref I p) :=
  ReflectWord.emit (ReflectWord.mix
    (ReflectSL.rels p (fun q => Test.compile p y (v q))) (ReflectSL.mark p y) z)

theorem reflection_eq (v : Bits t → Test I) (y : I) (z : Bits (span p t)) :
    let r := ReflectWord.coin t (slots p) z
    reflection p v y z = chooseWord p y r.1 r.2.2 (v r.2.1) := by
  simp only [reflection,ReflectWord.mix,chooseWord,ReflectSL.rels,slots]
  split <;> rfl

theorem reflection_bound (v : Bits t → Test I) (h : ∀ z, Test.Bounded n L (v z)) (y : I)
    (z : Bits (span p t)) : (reflection p v y z).length ≤ cap p n L := by
  rw [reflection_eq]
  exact choose_length p y _ _ _ (h _)

abbrev Header (A : Type) (p n L b : ℕ) [Fact p.Prime] :=
  Bool × Bool × Bits (slots p) × A × Box A n L × Digits b × Bool × Bool

def stage (A : Type) [Fintype A] (n L b : ℕ) :
    Program (Header A p n L b) (Input (Ref A p) (cap p n L) b) :=
  letI : Finite (Box A n L) := finite_box _ _ _
  letI : Finite (Short (Ref A p) (cap p n L)) := finite_short _ _
  .table fun ⟨q,c,u,y,v,d,h,f⟩ =>
    (q,⟨chooseWord p y c u (unbox v),choose_length p y c u _ (unbox_bound v)⟩,
      d,h,f,some (.x (.Y none)))

def conversion (A : Type) [Fintype A] (n L b : ℕ) :=
  (stage p A n L b).seq (compiler (Ref A p) (cap p n L) b)

theorem conversion_time (A : Type) [Fintype A] (n L b m : ℕ) :
    (conversion p A n L b).time m = 2*(m+1) + 2*(m+1) := rfl

variable (φ : I ↪ Bus A (span p t)) (v : Bits t → Test I)
    (h : ∀ z, Test.Bounded n L (v z)) (y : I)

def feed (h : ∀ z, Test.Bounded n L (v z)) (x : Fields (span p t) b) :
    Bus (Header A p n L b) (span p t) :=
  let u := separate t (slots p) x.1
  fun k => (x.1 k,u.1,u.2.2,φ y k,
    enclose (translate (symbol φ k) (v u.2.1)) (translated_bound _ _ (h _)),x.2)

def phasePin (I : Type) (t n L : ℕ) : Option (Var (Ref I p) (Bits (span p t)) (cap p n L)) :=
  some (.x (.Y none))

variable [Fintype A]

theorem stage_ok (x : Fields (span p t) b) :
    (stage p A n L b).eval _ (feed p φ v y h (ordered p b t x)) =
      data (injectLetter p (Nat.succ_pos _) φ) (orderTape p t)
        (reflection p v y) (phasePin p I t n L) (reflection_bound p v h y) x := by
  funext k
  let r := ReflectWord.coin t (slots p) x.1
  let f := symbol φ k
  have he : separate t (slots p) ((ordered p b t x).1) = r :=
    (separate t (slots p)).apply_symm_apply _
  simp only [feed,he]
  simp only [stage,Program.eval,unbox_enclose,data,reflection_eq]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    exact (choose_ok f p y r.1 r.2.2 (v r.2.1)).symm
  · rfl

def output (h : ∀ z, Test.Bounded n L (v z)) (x : Fields (span p t) b) :=
  Program.contents ((conversion p A n L b).execute _ (feed p φ v y h x)).1

theorem output_ok (x : Fields (span p t) b) :
    output p φ v y h (ordered p b t x) =
      signals (injectLetter p (Nat.succ_pos _) φ) (orderTape p t)
        (reflection p v y) (reflection_bound p v h y) (phasePin p I t n L) x := by
  rw [output,Program.execute_spec,signals,Program.execute_spec,conversion,Program.eval,stage_ok]

end LinearTest.Time.Encode
