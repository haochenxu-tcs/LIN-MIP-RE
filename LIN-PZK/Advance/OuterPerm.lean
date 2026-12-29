import Advance.OuterPhi
import LinearTest.Sofic

/-! Presentations in normalized Hamming distance. Passing to the normal
closure is valid for every fixed word over an arbitrary filter. We choose
the empty representative at the identity. -/
noncomputable section
namespace LinearTest.Hon.Generate.OuterKit
open Hamming Filter Equiv Test Words
open scoped Classical Topology

variable {I : Type} {X : ℕ → Type} [∀ n, Fintype (X n)]
    {l : Filter ℕ} {R : Set (FreeGroup I)}
    {v : ∀ n, I → Perm (X n)}

def Models (R : Set (FreeGroup I)) (v : ∀ n, I → Perm (X n)) (l : Filter ℕ) : Prop :=
  ∀ w ∈ R, Tendsto (fun n => d (FreeGroup.lift (v n) w) 1) l (𝓝 0)

theorem Models.equal (h : Models R v l) {a b : FreeGroup I}
    (he : PresentedGroup.mk R a = PresentedGroup.mk R b) :
    Tendsto (fun n => d (FreeGroup.lift (v n) a) (FreeGroup.lift (v n) b)) l (𝓝 0) := by
  let e := fun n => FreeGroup.lift (v n)
  letI := Sofic.normal e l
  have hs : Subgroup.normalClosure R ≤ Sofic.kernel e l :=
    Subgroup.normalClosure_le_normal (fun _ hw => h _ hw)
  have ht : Tendsto (fun n => d (e n (a*b⁻¹)) 1) l (𝓝 0) := by
    apply hs
    rw [← PresentedGroup.mk_eq_one_iff,map_mul,map_inv,he,mul_inv_cancel]
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change d (e n (a*b⁻¹)) 1 = d (e n a) (e n b)
  rw [map_mul,map_inv,← invariant.right (e n b) (_ * _),inv_mul_cancel_right,one_mul]

def repr (g : PresentedGroup R) : FreeGroup I :=
  if g = 1 then 1 else (PresentedGroup.mk_surjective R g).choose

theorem mk_repr (g : PresentedGroup R) : PresentedGroup.mk R (repr g) = g := by
  unfold repr
  split
  · next h => rw [map_one,h]
  · exact (PresentedGroup.mk_surjective R g).choose_spec

def realize (R : Set (FreeGroup I)) (v : ∀ n, I → Perm (X n)) (n : ℕ)
    (g : PresentedGroup R) : Perm (X n) := FreeGroup.lift (v n) (repr g)

omit [∀ n, Fintype (X n)] in
theorem realize_one (R : Set (FreeGroup I)) (v : ∀ n, I → Perm (X n)) (n : ℕ) :
    realize R v n 1 = 1 := by
  rw [realize,repr,if_pos rfl,map_one]

theorem Models.mul (h : Models R v l) (a b : PresentedGroup R) :
    Tendsto (fun n => d (realize R v n a * realize R v n b)
      (realize R v n (a*b))) l (𝓝 0) := by
  have he : PresentedGroup.mk R (repr a * repr b) = PresentedGroup.mk R (repr (a*b)) := by
    rw [map_mul,mk_repr,mk_repr,mk_repr]
  simpa only [realize,map_mul] using h.equal he

theorem Models.eval (h : Models R v l) (x : FreeGroup I) :
    Tendsto (fun n => d (realize R v n (PresentedGroup.mk R x))
      (FreeGroup.lift (v n) x)) l (𝓝 0) :=
  h.equal (mk_repr _)

theorem Models.gen (h : Models R v l) (a : I) :
    Tendsto (fun n => d (realize R v n (PresentedGroup.of a)) (v n a)) l (𝓝 0) := by
  simpa only [FreeGroup.lift.of] using h.eval (FreeGroup.of a)

theorem Models.word (h : Models R v l) (w : W I) :
    Tendsto (fun n => d (realize R v n (PresentedGroup.mk R (FreeGroup.mk w)))
      (Words.word (Atom.orient (v n)) w)) l (𝓝 0) := by
  simpa only [Recovery.eval_word] using h.eval (FreeGroup.mk w)

end LinearTest.Hon.Generate.OuterKit
