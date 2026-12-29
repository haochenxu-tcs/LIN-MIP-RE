import TupleTape

/-!
# A common-period experiment for a finite family of indexed tests

Choose a test index uniformly and map a common random parameter to the
individual parameter law of that test. All tests read one family of named
tables. A change of names may identify different occurrences, including
across different tests. The bound on distinct observations counts query
names, offsets and the predicate together.
-/
noncomputable section
namespace PZK.MixedTape
open LinearTest LinearTest.ChartsRecovery LinearTest.Chart LinearTest.Table8 Finset
open PZK.Tuple.Template (Section entry entry_read)
open scoped BigOperators Classical

variable {I J Ω : Type} [Fintype I] [Fintype Ω] {M : ℕ}

abbrev Test := Tape 8 Style Bin

variable (ty : J → Style) (Q : I → Test) (addr : ∀ i, (Q i).J → J)
  (sample : ∀ i, Ω → (Q i).Ω)

def tape : Test where
  J := J
  Ω := I × Ω
  ty := ty
  ar p := (Q p.1).ar (sample p.1 p.2)
  name p k := addr p.1 ((Q p.1).name (sample p.1 p.2) k)
  off p := (Q p.1).off (sample p.1 p.2)
  accept p := (Q p.1).accept (sample p.1 p.2)

def bits := binary (tape ty Q addr sample) dec

theorem limited {q : ℕ} {F : Finset (Fin 8 → ℤ)} (h : ∀ i, Limited (Q i) q F) :
    Limited (tape ty Q addr sample) q F :=
  fun p => h p.1 (sample p.1 p.2)

theorem bits_limited {q : ℕ} {F : Finset (Fin 8 → ℤ)} (h : ∀ i, Limited (Q i) q F) :
    Limited (bits ty Q addr sample) (q * 101) F :=
  bounded_bits _ _ (limited ty Q addr sample h)

variable (ht : ∀ i j, ty (addr i j) = (Q i).ty j)
  (hu : ∀ i (g : (Q i).Ω → ℝ), (𝔼 w, g (sample i w)) = 𝔼 u, g u)

def pull (f : ∀ j, Section M (ty j)) (i : I) : Tape.Tables layout (Q i) M :=
  fun j => entry (ht i j) (f (addr i j))

section
variable [NeZero M]
include hu

theorem law (f : Tape.Tables layout (tape ty Q addr sample) M) :
    joint layout (tape ty Q addr sample) M f =
      𝔼 i, joint layout (Q i) M (pull ty Q addr ht f i) := by
  unfold joint torusLoss
  dsimp only [tape]
  rw [Run.mean_pair]
  apply expect_congr rfl
  intro i _
  rw [← hu i]
  apply expect_congr rfl
  intro w _
  apply congrArg ChartsRecovery.rate
  funext z
  apply congrArg ((Q i).accept (sample i w))
  funext k
  exact (entry_read (ht i _) _ _).symm

theorem bit_law (f : Tape.Tables layout (bits ty Q addr sample) M) :
    joint layout (bits ty Q addr sample) M f =
      𝔼 i, joint layout (Q i) M (pull ty Q addr ht
          (ChartsRecovery.unpack layout (tape ty Q addr sample) dec f) i) :=
  (binary_law ..).trans (law ty Q addr sample ht hu _)

theorem pack_law (f : Tape.Tables layout (tape ty Q addr sample) M) :
    joint layout (bits ty Q addr sample) M
        (ChartsRecovery.pack layout (tape ty Q addr sample) dec enc f) =
      𝔼 i, joint layout (Q i) M (pull ty Q addr ht f i) :=
  (ChartsRecovery.pack_law _ _ _ _ enc_dec f).trans (law ty Q addr sample ht hu f)

end

/-- An individual error is bounded by the mixture error times the
number of tests. This number is independent of the input length. -/
theorem branch_le [NeZero M] (f : Tape.Tables layout (tape ty Q addr sample) M)
    (i : I) (hu : ∀ i (g : (Q i).Ω → ℝ), (𝔼 w, g (sample i w)) = 𝔼 u, g u) :
    joint layout (Q i) M (pull ty Q addr ht f i) ≤
      Fintype.card I * joint layout (tape ty Q addr sample) M f := by
  rw [law ty Q addr sample ht hu, Fintype.card_mul_expect]
  exact single_le_sum (fun j _ => joint_nn ..) (mem_univ i)

/-- A tuple distinguishes ordered names and offsets, and the complete
Boolean decision table. Accidental repetitions of a parameter cost no
additional support. -/
structure Signature (J L : Type) where
  ar : ℕ
  name : Fin ar → J
  off : Fin ar → Fin 8 → ℤ
  accept : (Fin ar → L) → Prop

def signature {L : Type} (T : Tape 8 Style L) (ω : T.Ω) : Signature T.J L :=
  ⟨T.ar ω,T.name ω,T.off ω,T.accept ω⟩

def support {L : Type} (T : Tape 8 Style L) : ℕ := (univ.image (signature T)).card

def rename {J' L : Type} (a : J' → J) (s : Signature J' L) : Signature J L :=
  ⟨s.ar,a ∘ s.name,s.off,s.accept⟩

theorem support_le : support (tape ty Q addr sample) ≤ ∑ i, support (Q i) := by
  let B := fun i => (univ.image (signature (Q i))).image (rename (addr i))
  have h : univ.image (signature (tape ty Q addr sample)) ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨⟨i,w⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨signature (Q i) (sample i w),mem_image_of_mem _ (mem_univ _),rfl⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans
    (sum_le_sum (fun i _ => card_image_le)))

private def expand (s : Signature J Bin) : Signature (J × Fin 101) Bool :=
  let e := ChartsRecovery.index s.ar 101
  ⟨s.ar * 101,fun j => (s.name (e.symm j).1,(e.symm j).2),
    fun j => s.off (e.symm j).1,fun z => s.accept (fun i => dec (fun b => z (e (i,b))))⟩

theorem binary_support_le (T : Test) : support (binary T dec) ≤ support T := by
  have h : univ.image (signature (binary T dec)) ⊆ (univ.image (signature T)).image expand := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨signature T w,mem_image_of_mem _ (mem_univ _),rfl⟩
  exact (card_le_card h).trans card_image_le

theorem bits_support_le : support (bits ty Q addr sample) ≤ ∑ i, support (Q i) :=
  (binary_support_le _).trans (support_le ty Q addr sample)

theorem support_bound {L : Type} (T : Tape 8 Style L) : support T ≤ Fintype.card T.Ω :=
  card_image_le.trans_eq card_univ

end PZK.MixedTape
