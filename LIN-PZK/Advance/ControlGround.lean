import Advance.ControlUniversal
import LinearTest.RankSequence

/-! Delete the external letters of the finite packet. This restriction
to the first factor is sound for the true integral chart. The resulting
tests are actual ground relations, usable on ranks carrying only the
ground alphabet. All types in V are included, even those currently
absent from the sampled tape. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom
open scoped Classical Matrix

variable {r : ℕ} {I J H G : Type} [Fintype I] [Group G]

def strip : W (Controls r) → W (Ground r)
  | [] => []
  | (.inl x,b) :: w => (x,b) :: strip w
  | (.inr _,_) :: w => strip w

def inflate (u : Ground r → G) : Controls r → G := Sum.elim u (fun _ => 1)

theorem strip_eval (u : Ground r → G) (w : W (Controls r)) :
    word (orient u) (strip w) = word (orient (inflate u)) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨x,b⟩
    cases x with
    | inl x => rw [strip,word,word,ih]; rfl
    | inr a =>
      have he : orient (inflate u) (.inr a,b) = 1 := by
        cases b <;> simp [orient,inflate]
      rw [strip,word,he,one_mul,ih]

def groundLaw (w : Law r) : ExternalPorts.Law (ground r) :=
  ⟨strip w.val,by
    let f : ChartGroup r →* Chart.Block 3 r := MonoidHom.fst _ _
    have he : inflate (ground r) = fun x => f (motion x) := by funext x; cases x <;> rfl
    rw [strip_eval,he,word_hom,w.property,map_one]⟩

def groundTests (V : I → Shape r) : Finset (ExternalPorts.Law (ground r)) :=
  (allTests V).image groundLaw

def liftLaw (w : ExternalPorts.Law (ground r)) : Law r :=
  ⟨rename Sum.inl w.val,by
    rw [rename_eval]
    change word (orient (fun x => groundIncl r (ground r x))) w.val = 1
    rw [word_hom,w.property,map_one]⟩

def groundList (V : I → Shape r) : ChartList r := (groundTests V).image liftLaw

def addGround (V : I → Shape r) (P : Relators r J H) : Relators r J H :=
  {P with chart := groundList V ∪ P.chart}

theorem hasGround (V : I → Shape r) (P : Relators r J H) :
    groundList V ⊆ (addGround V P).chart := Finset.subset_union_left

theorem keepsGround (V : I → Shape r) (P : Relators r J H) :
    P.chart ⊆ (addGround V P).chart := Finset.subset_union_right

theorem sameInner (V : I → Shape r) (P : Relators r J H) :
    (addGround V P).inner = P.inner := rfl

theorem satisfies_all (V : I → Shape r) (u : Ground r → G)
    (h : ∀ w ∈ groundTests V, word (orient u) w.val = 1) :
    Satisfies (inflate u) (allTests V) := by
  intro a ha
  rw [← strip_eval]
  exact h (groundLaw a) (Finset.mem_image_of_mem _ ha)

theorem ground_certified (V : I → Shape r) (u : Ground r → G)
    (h : ∀ w ∈ groundTests V, word (orient u) w.val = 1)
    (F : Finset (Lattice r)) : Certified V F (inflate u) :=
  certify_all (satisfies_all V u h) F

end LinearTest.Hon.Generate.Center
