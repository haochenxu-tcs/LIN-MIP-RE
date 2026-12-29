import ConvertRun
import InputBudget

/-! Binary projection and scan budget for the indexed alphabet. -/

namespace PZK.Input.Index.Block
open LinearTest LinearTest.Parity LinearTest.Time LinearTest.Time.Encode
  PZK.Binary Transducer
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
set_option Elab.async false
noncomputable local instance : Fintype template.Token := template.finite_token

variable {H : Type} {p L s : ℕ} [Fact p.Prime] (D : Block H p L s) (u : Instance)

/-- All external digits are read from the nine ordinary residue entries. -/
def digits (d : ℕ) (H : Type) (m : ℕ) :
    IndexedTape.Letter Key (Draw.GroupAt d) H → Bus (Symbols H) m
  | none => fun _ => .inl none
  | some (.inl (.inl g)) => fun _ => .inl (some (.inl g))
  | some (.inl (.inr g)) => fun i => .inr (plane g.val i.val)
  | some (.inr j) => fun _ => .inl (some (.inr j))

theorem digits_eq : digits (Address.level u.m+1) H (span p (D.compressed u)) = D.alphabet u := by
  funext a i
  rcases a with _ | ((g|g)|j) <;> rfl

/-- Execute on the flat fair tape. Program, width and source are
parameters. The only operation on the source selector is one call. -/
def compute (d : ℕ) {S : Type} {n k b t N : ℕ} (he : N = t+k+1+b+2)
    (P : Program (Convert.In (Symbols H) n L k b) (Convert.Out S))
    (pick : Bits t → Test (IndexedTape.Letter Key (Draw.GroupAt d) H) × ℕ)
    (h : ∀ z, Test.Bounded n L (pick z).1) (x : Bits N) :=
  Convert.process P (digits d H (t+k+1)) none pick h
    (Convert.unpack (t+k+1) b (fun i => x (Fin.cast he.symm i)))

noncomputable section
variable [Fintype H]
abbrev ar := width*101
abbrev len (p L : ℕ) := IndexedTape.Plan.length p L
abbrev count (p L : ℕ) := WordGame.bits (cap p ar (len p L))
abbrev bits := D.compressed u + TestCost.extra p ar (len p L)

def program (H : Type) [Fintype H] (p L : ℕ) [Fact p.Prime] :=
  conversion p (Symbols H) ar (len p L) (count p L)

omit [Fintype H] in
theorem field_count : D.bits u = D.compressed u + slots p + 1 + count p L + 2 := by
  simp only [bits,TestCost.extra,count,cap,slots,Nat.mul_one,Nat.add_assoc]

variable (pick : Bits (D.compressed u) → Test (IndexedTape.Letter Key (Group u) H) × ℕ)
  (h : ∀ z, (pick z).1 = TestResample.compact (D.tests u) z)

omit [Fintype H] in
theorem pick_valid (h : ∀ z, (pick z).1 = TestResample.compact (D.tests u) z) (z) :
    Test.Bounded ar (len p L) (pick z).1 := by
  rw [h]
  exact TestResample.bounded _ (D.suite.bounded u) z

def output (h : ∀ z, (pick z).1 = TestResample.compact (D.tests u) z) (x : Bits (D.bits u)) :=
  compute (Address.level u.m+1) (D.field_count u) (program H p L) pick (D.pick_valid u pick h) x

private theorem onBits_congr {A I : Type} [Fintype A] {p n L t : ℕ} [Fact p.Prime]
    (φ : I ↪ Bus A (span p t)) (y : I) {v w : Bits t → Test I}
    (hv : ∀ z, Test.Bounded n L (v z)) (hw : ∀ z, Test.Bounded n L (w z))
    (he : ∀ z, v z = w z) (x) :
    Convert.onBits p φ v y hv x = Convert.onBits p φ w y hw x := by
  obtain rfl := funext he
  rfl

theorem output_eq (x : Bits (D.bits u)) :
    D.output u pick h x = (D.records u x,
      (pick (Convert.select p (D.compressed u) ar (len p L) x)).2 +
        Convert.overhead p ar (len p L) (D.compressed u)) := by
  unfold output compute
  rw [D.digits_eq u]
  refine (Convert.sample_spec p (D.alphabet u) none pick (D.pick_valid u pick h) x).trans ?_
  apply congrArg (fun a => (a,_))
  exact onBits_congr (D.alphabet u) none (D.pick_valid u pick h)
    (TestResample.bounded _ (D.suite.bounded u)) h x

variable (c : Nat.Partrec.Code)

omit [Fintype H] in
theorem compressed_bounded : Bounded (fun x => D.compressed (instanceOfCode c x)) :=
  (Budget.tape_bound D c).below fun x => (D.compressed_le (instanceOfCode c x)).trans Nat.lt_two_pow_self

omit [Fintype H] in
theorem conversion_bounded : Bounded (fun x =>
    Convert.overhead p ar (len p L) (D.compressed (instanceOfCode c x))) := by
  have hs := ((D.compressed_bounded c).add (Bounded.scalar (slots p))).add (Bounded.scalar 1)
  have hm := hs.add (Bounded.scalar 1)
  have hw := hm.scale 10
  have ha := (TestRun.width_bounded ar (len p L) hw).add hw
  exact (hm.mul (((ha.add (Bounded.scalar (slots p))).add
    (Bounded.scalar (count p L))).add (Bounded.scalar 12))).add (hm.scale 4)

end
end PZK.Input.Index.Block
