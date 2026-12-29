import Advance.ControlInside
import Advance.ControlGround

/-! D.2(ii) from a finite list, via the image in the Hamming limit.
An arbitrary fixed word that vanishes in this particular image has
zero limiting Hamming distance to the identity by construction. There
is no hypothesis about untested relations of the integral matrix group. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom Equiv Filter Hamming
open scoped Classical Matrix Topology

variable {r : ℕ} {I L : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    (Y : ∀ i, Ground r → Perm (X i)) (V : I → Shape r) {l : Filter ℕ}

def observed (Y : ∀ i, Ground r → Perm (X i)) (l : Filter ℕ) :
    Controls r → OuterKit.Limit X l :=
  inflate (OuterKit.read l Y)

theorem observed_word (l : Filter ℕ) (w : W (Ground r)) :
    (word (orient (internal (observed Y l))) w).val =
      OuterKit.project l (fun i => word (orient (Y i)) w) := by
  rw [internal_word]
  exact OuterKit.readWord (R:=Y) (l:=l) w

theorem observed_laws (l : Filter ℕ) :
    ChartsRecovery.Laws (internal (observed Y l)) Y l := by
  intro w hw
  have he := observed_word Y l w
  rw [hw,Subgroup.coe_one] at he
  exact (OuterKit.project_eq (l:=l) _ (1 : ∀ i, Perm (X i))).mp
    (he.symm.trans (map_one _).symm)

def FollowsTests (Y : ∀ i, Ground r → Perm (X i)) (V : I → Shape r) (l : Filter ℕ) : Prop :=
  ∀ w ∈ groundTests V, Tendsto (fun i => ExternalPorts.relCost w (Y i)) l (𝓝 0)

theorem observed_certified (ht : FollowsTests Y V l) (F : Finset (Lattice r)) :
    Certified V F (observed Y l) := by
  apply ground_certified V (OuterKit.read l Y) _ F
  intro w hw
  rw [OuterKit.readWord]
  exact ((OuterKit.project_eq (l:=l) _ (1 : ∀ i, Perm (X i))).mpr
    (ht w hw)).trans (map_one _)

variable [Fintype L] [Nonempty L] [∀ i, Nonempty (X i)]

theorem block_recovery (ht : FollowsTests Y V l) (hl : l ≤ atTop)
    {q : ℕ} {F : Finset (Lattice r)} (Q : ℕ → Tape r I L)
    (hq : ∀ i, Limited (Q i) q F) (π : ∀ i, (Q i).J → X i → L)
    (hloss : Tendsto (fun i => nativeLoss (Q i) (fun j => guardWord (V j)) Draw.translate
      (ChartsRecovery.read (Y i)) (π i)) l (𝓝 0)) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables V (Q i) (M i)),
      Tendsto (fun i => joint V (Q i) (M i) (f i)) l (𝓝 0) := by
  let u := observed Y l
  have h := observed_certified Y V ht ∅
  exact word_sequence Y V (fun j => guardWord (V j)) Draw.translate
    (internal u) (fun j => guards u (V j)) (fun j => guarded u (V j))
    (inverseShift u) h.nativeT (fun j => guards_property u (V j) (h.guardT j))
    (internal_closure u) (fun j => guarded_closure u (V j))
    (inverseShift_add h) (inverseShift_central h) (inverseShift_kernel h)
    (fun j => guarded_eval u (V j))
    (fun z => inverseShift_word (observed_certified Y V ht {z}) z (Finset.mem_singleton_self z))
    (observed_laws Y l) hl Q hq π hloss

end LinearTest.Hon.Generate.Center
