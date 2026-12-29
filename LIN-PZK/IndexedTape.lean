import LinearTest.DrawCommon
import LinearTest.TableBinary
import LinearTest.TableMove

/-!
# Compiling arbitrary keyed eight-dimensional tapes into mask words

The bit name is the pair of a fixed key and a bit number. The address
is supplied by an external letter. A query may use the same name at
multiple ports, and the arity may depend on the whole random tape.
-/
noncomputable section
namespace PZK.IndexedTape
open LinearTest LinearTest.ChartsRecovery LinearTest.Chart LinearTest.Table8
  LinearTest.Parity LinearTest.Draw LinearTest.BitGame LinearTest.BitGame.ExternalPorts
  LinearTest.Test Finset
open scoped BigOperators Classical

abbrev shifts := univ.image move
abbrev Key (K : Type) := K × Fin 101
abbrev Motion (F : Type) := Ground 8 ⊕ F
abbrev Letter (K F H : Type) := Name (Motion F) (Key K) H

structure Plan (K F : Type) (n : ℕ) where
  source : Tape 8 Style Bin
  [pop : Nonempty source.Ω]
  key : source.J → K
  addr : source.J → F
  ty : K → Style
  style : ∀ j, ty (key j) = source.ty j
  bounded : Limited source n shifts

namespace Plan
attribute [instance] pop
variable {K F H : Type} {n : ℕ} (P : Plan K F n)

def bit := binary P.source dec

theorem limited : Limited P.bit (n*101) shifts := bounded_bits _ _ P.bounded

def label (j : P.bit.J) : Key K × F :=
  ((P.key j.1,j.2),P.addr j.1)

def access (a : P.source.Ω) : Access (Motion F) (Ground 8) (Key K) F :=
  via (k := P.bit.ar a)
    (fun i => (translate (P.bit.off a i),P.label (P.bit.name a i)))
    (fun z => decide (P.bit.accept a z)) (rename Sum.inl) (fun g => [(.inr g,true)])

def target : Tape 8 Style Bool where
  J := Key K × F
  Ω := P.source.Ω
  ty j := P.ty j.1.1
  ar := P.bit.ar
  name a i := P.label (P.bit.name a i)
  off := P.bit.off
  accept a z := decide (P.bit.accept a z) = true

theorem target_limited : Limited P.target (n*101) shifts := P.limited

abbrev Section (M : ℕ) (s : Style) := (Fin (layout s).width → ZMod M) → Bool

def cast {M : ℕ} {s t : Style} (h : s = t) (v : Section M s) : Section M t := h ▸ v

theorem cast_read {M : ℕ} {s t : Style} (h : s = t) (v : Section M s) (x : Fin 8 → ZMod M) :
    cast h v (reduced M (layout t).v x) = v (reduced M (layout s).v x) := by
  subst t
  rfl

variable {M : ℕ}

def back (f : Tape.Tables layout P.target M) : Tape.Tables layout P.bit M :=
  fun j => cast (P.style j.1) (f (P.label j))

def decode (f : Tape.Tables layout P.target M) : Tape.Tables layout P.source M :=
  unpack layout P.source dec (P.back f)

theorem back_read (f : Tape.Tables layout P.target M) (j : P.bit.J) (x : Fin 8 → ZMod M) :
    P.back f j (reduced M (layout (P.bit.ty j)).v x) =
    f (P.label j) (reduced M (layout (P.target.ty (P.label j))).v x) :=
  cast_read (P.style j.1) _ _

theorem decode_law [NeZero M] (f : Tape.Tables layout P.target M) :
    joint layout P.target M f = joint layout P.source M (P.decode f) := by
  refine Eq.trans ?_ (binary_law layout P.source dec (P.back f))
  change _ = joint layout P.bit M (P.back f)
  unfold joint torusLoss
  apply expect_congr rfl
  intro a _
  apply congrArg rate
  funext z
  simp only [target,decide_eq_true_eq]
  apply congrArg (P.bit.accept a)
  funext i
  exact (P.back_read _ _ _).symm

def check (a : P.source.Ω) (z : Bits (P.bit.ar a)) : Check (Motion F) (Key K) H :=
  .query (P.access a).native.u (P.access a).native.accept z

theorem check_bounded (a : P.source.Ω) (z : Bits (P.bit.ar a)) :
    BitGame.Bounded (n*101) (Draw.width shifts + 1) (P.check (H := H) a z) := by
  refine ⟨(P.limited a).1,fun i => ?_⟩
  change (rename Sum.inl (translate (P.bit.off a i)) ++
    [(Sum.inr (P.label (P.bit.name a i)).2,true)]).length ≤ _
  simp only [rename,List.length_append,List.length_map,List.length_cons,List.length_nil]
  exact Nat.add_le_add_right (Draw.width_le shifts _ ((P.limited a).2 i)) _

/-- Use the first arity-many bits of one fixed-width fair pattern. -/
def split {j k : ℕ} (h : j ≤ k) : Bits k ≃ Bits j × Bits (k-j) :=
  (Equiv.cast (congrArg Bits (Nat.add_sub_of_le h).symm)).trans (divide j (k-j))

def trim {j k : ℕ} (h : j ≤ k) (z : Bits k) : Bits j := (split h z).1

theorem trim_law {j k : ℕ} (h : j ≤ k) (f : Bits j → ℝ) :
    (𝔼 z, f (trim h z)) = 𝔼 y, f y := by
  refine Eq.trans (Fintype.expect_equiv (split h) _ (fun p => f p.1) (fun _ => rfl)) ?_
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]

abbrev Random := P.source.Ω × Bits (n*101)

def tests (H : Type) (p : ℕ) (z : P.Random) : Test (Letter K F H) :=
  emit p (P.check z.1 (trim (P.limited z.1).1 z.2))

theorem pattern_law (H : Type) (p : ℕ) (f : Test (Letter K F H) → ℝ) :
    (𝔼 z, f (P.tests H p z)) =
      𝔼 a, 𝔼 b, f (branch p (fun x => (P.access x).native) a b) := by
  rw [← univ_product_univ,expect_product]
  exact expect_congr rfl (fun a _ =>
    trim_law (P.limited a).1 (fun b => f (emit p (P.check a b))))

theorem dominates (H : Type) (p : ℕ) :
    Dominates p (fun a => (P.access a).native) (P.tests H p) 1 := by
  intro w
  rw [one_mul]
  exact (P.pattern_law H p (fun a => if a = w then 1 else 0)).symm.le

def draw {t : ℕ} (e : Bits t ≃ P.source.Ω) : Bits (t+n*101) ≃ P.Random :=
  (divide t (n*101)).trans (Equiv.prodCongr e (Equiv.refl _))

def fair {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) (p : ℕ) (z : Bits (t+n*101)) :=
  P.tests H p (P.draw e z)

theorem fair_law {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) (p : ℕ)
    (f : Test (Letter K F H) → ℝ) :
    (𝔼 z, f (P.fair e H p z)) = 𝔼 z, f (P.tests H p z) :=
  Fintype.expect_equiv (P.draw e) _ _ (fun _ => rfl)

theorem fair_bounded {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) (p : ℕ)
    (z : Bits (t+n*101)) :
    Test.Bounded (n*101) (BitGame.width p (Draw.width shifts + 1)) (P.fair e H p z) :=
  emit_bounded _ _ _ _ (P.check_bounded _ _)

end Plan
end PZK.IndexedTape
