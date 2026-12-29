import Recovery.HonSystem

/-! # One assignment proving all the conjugation and anchor laws

The outer matrices are the actual chart and bit matrices of the honest
table together with cyclic shears. Lift the whole tuple through one
homomorphism of integral tags, leaving no independent choice of tag
matrices in each conjugation test. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 160000
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J H : Type} [Fintype J] [Fintype H]

abbrev Act (P : Plan r k O) (M p : ℕ) [Fact p.Prime] :=
  Action p (action r P.m M) P.J
abbrev Ent (P : Plan r k O) (M p : ℕ) [Fact p.Prime] :=
  Entry p (action r P.m M) P.J

variable (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M p : ℕ) [Fact p.Prime] (f : (B.plan i).HonestTable V M)
  (T : Three → H → Ent (B.plan i) M p)

def outer : Outer r J H → Act (B.plan i) M p
  | .inl g => act p (action r (B.plan i).m M) ((B.plan i).paint V M f) (inr (ground r g,1))
  | .inr (.inl j) => act p (action r (B.plan i).m M) ((B.plan i).paint V M f)
      (inl (Tag.Bits.originalMark (ZMod 2) _ Three (B.e i j)))
  | .inr (.inr (.inl (a,h))) => shear p (action r (B.plan i).m M) a (T a h)
  | .inr (.inr (.inr a)) => act p (action r (B.plan i).m M) ((B.plan i).paint V M f)
      (inr (1,reduction (B.plan i).m a.val))

def evaluate {G : Type} [Group G] (φ : Outer r J H → G) : Native r J H → Tag.Integral G Three
  | none => Tag.mark G Three
  | some (.inl g) => inr (φ (.inl g))
  | some (.inr (.inl j)) => inr (φ (.inr (.inl j)))
  | some (.inr (.inr (a,.inl (.inl h)))) => inr (φ (.inr (.inr (.inl (a,h)))))
  | some (.inr (.inr (_,.inl (.inr l)))) => specialize φ (tag _ (some l))
  | some (.inr (.inr (_,.inr u))) => inr (φ (.inr (.inr (.inr u))))

theorem evaluate_eq {G : Type} [Group G] (φ : Outer r J H → G) (a : Native r J H) :
    evaluate φ a = specialize φ (value a) := by
  rcases a with _|g|j|⟨a,(h|l)|u⟩
  · exact (specialize_mark φ).symm
  · exact (specialize_letter φ (.inl g)).symm
  · exact (specialize_letter φ (.inr (.inl j))).symm
  · exact (specialize_letter φ (.inr (.inr (.inl (a,h))))).symm
  · rfl
  · exact (specialize_letter φ (.inr (.inr (.inr u)))).symm

def model (a : Native r J H) : (B.plan i).Element M p :=
  evaluate (outer B i V M p f T) a

def extraAux : Three × (H ⊕ Key (Outer r J H)) → (B.plan i).Element M p
  | (a,.inl h) => inr (shear p (action r (B.plan i).m M) a (T a h))
  | (_,.inr l) => specialize (outer B i V M p f T) (tag _ (some l))

namespace System
variable (A : System r k J H)

def aux : (A.pad B i).Auxiliary M p :=
  reserveAux _ _ _ V M p f (extraAux B i V M p f T)

theorem anchored :
    (A.pad B i).Anchored V M p f (A.aux B i V M p f T) ((A.roster B).name i) :=
  reserve_anchored _ _ _ V M p f (extraAux B i V M p f T)

def Valid : Prop := ∀ x,
  DualHonest (lin p (action r (B.plan i).m M) (B.plan i).J)
    (marked p (action r (B.plan i).m M) (B.plan i).J)
    (model B i V M p f T) (A.extra x)

end System
end LinearTest.Hon

