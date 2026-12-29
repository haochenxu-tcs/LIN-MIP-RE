import ConvertBlock
import TestCode

/-!
# Executing the row converter

The fixed program and the column reader are parameters. All varying
indices in this part use the literal bits. The selector for the bounded
test is evaluated once. A column of the input to the program carries
one symbol for each occurrence of a native letter.
-/

namespace PZK.Convert
open LinearTest LinearTest.Time LinearTest.Time.Encode LinearTest.Parity
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
set_option Elab.async false

variable {A I S : Type} {n L k b t : ℕ}

abbrev In (A : Type) (n L k b : ℕ) :=
  Bool × Bool × Bits k × A × Box A n L × Digits b × Bool × Bool

abbrev Out (S : Type) := Bool × Bool × (Fin 4 → S)

def partition (t k : ℕ) : Bits (t+k+1) ≃ Bool × Bits t × Bits k :=
  (Fin.consEquiv (fun _ : Fin (t+k+1) => Bool)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (split t k))

def part (f : I → A) (u : Test.W I) (h : u.length ≤ L) : Part A L :=
  ⟨u.map (fun a => (f a.1,a.2)),by simpa using h⟩

def pack (f : I → A) : ∀ v : Test I, Test.Bounded n L v → Box A n L
  | .raw w,h => .inl (part f w h)
  | .mask a,h => .inr (.inl
      ⟨a.attach.map (fun c => (part f c.val.1 (h.2 _ c.property),c.val.2)),
        by simpa using h.1⟩)
  | .second u v,h => .inr (.inr (part f u h.1,part f v h.2))

theorem pack_eq (f : I → A) (v : Test I) (h : Test.Bounded n L v) :
    pack f v h = enclose (translate f v) (translated_bound f v h) := by
  cases v with
  | raw _ | second _ _ => rfl
  | mask l =>
    apply congrArg Sum.inr
    apply congrArg Sum.inl
    apply Subtype.ext
    apply List.ext_getElem (by simp [translate])
    intro i hi hj
    simp only [List.getElem_map,List.getElem_attach]
    rfl

/-- Per-column preparation cost. The nine binary entries of a group
name may be scanned anew for each requested bit. The symbol at that
column of a static name is obtained by copying one finite symbol. -/
def preparation (n L k b m : ℕ) : ℕ :=
  let w := 10 * (m+1)
  (m+1) * (TestRun.width n L w + w + k + b + 12)

def process (P : Program (In A n L k b) (Out S))
    (φ : I → Bus A (t+k+1)) (y : I)
    (pick : Bits t → Test I × ℕ) (h : ∀ u, Test.Bounded n L (pick u).1)
    (x : Fields (t+k+1) b) :
    TapeRecord (RowKey (t+k+1) b) (Bus S (t+k+1)) × ℕ :=
  let r := partition t k x.1
  let s := pick r.2.1
  let a := fun i => (x.1 i,r.1,r.2.2,φ y i,pack (fun j => φ j i) s.1 (h r.2.1),x.2)
  let out := execute (Nat.succ_pos _) P x a
  (out.1,s.2 + preparation n L k b (t+k+1) + out.2)

noncomputable section
variable [Fintype A] (p : ℕ) [Fact p.Prime] (φ : I ↪ Bus A (span p t)) (y : I)
  (pick : Bits t → Test I × ℕ) (h : ∀ u, Test.Bounded n L (pick u).1)

abbrev select (p : ℕ) [Fact p.Prime] (t n L : ℕ) (x : Bits (t + TestCost.extra p n L)) :=
  (partition t (slots p) (tapeEquiv p t n L x).1).2.1

def sample (h : ∀ u, Test.Bounded n L (pick u).1) (x : Bits (t + TestCost.extra p n L)) :=
  process (conversion p A n L (WordGame.bits (cap p n L))) φ y pick h (tapeEquiv p t n L x)

def overhead (p : ℕ) [Fact p.Prime] (n L t : ℕ) :=
  preparation n L (slots p) (WordGame.bits (cap p n L)) (span p t) + 4 * (span p t+1)

theorem sample_spec (x : Bits (t + TestCost.extra p n L)) :
    sample p φ y pick h x =
      (onBits p φ (fun z => (pick z).1) y h x,
        (pick (select p t n L x)).2 + overhead p n L t) := by
  unfold sample process
  simp only [pack_eq]
  apply Prod.ext
  · rfl
  · dsimp only
    rw [Nat.add_assoc]
    exact congrArg (fun z => (pick (select p t n L x)).2 +
      (preparation n L (slots p) (WordGame.bits (cap p n L)) (span p t) + z))
      (clock p φ (fun z => (pick z).1) y h (tapeEquiv p t n L x))

end
end PZK.Convert
