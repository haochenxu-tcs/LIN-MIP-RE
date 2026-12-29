import Recovery.HonLaws

/-! # The fixed roster is realized by the canonical assignment. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 160000
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J H : Type} [Fintype J] [Fintype H]
variable (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M p : ℕ) [Fact p.Prime] (f : (B.plan i).HonestTable V M)
  (T : Three → H → Ent (B.plan i) M p)


namespace System
variable (A : System r k J H)
theorem assignBit (P : Plan r k O) (W : O → Shape r)
    (n q : ℕ) [Fact q.Prime] (t : P.HonestTable W n) (u : P.Auxiliary n q) (j : P.J) :
    P.assignment W n q t u (.inl (some (.inr (.inl j)))) =
      inr (act q (action r P.m n) (P.paint W n t)
        (inl (Tag.Bits.originalMark (ZMod 2) _ Three j))) := rfl

theorem cleanEmbed (P : Plan r k O) (d : ℕ) (Q : Type) [Fintype Q] (W : O → Shape r)
    (n q : ℕ) [Fact q.Prime] (t : P.HonestTable W n) (g : Ground r) :
  (padded d Q P).embed W n q t (ground r g,1) = P.embed W n q t (ground r g,1) := by
  simp only [Plan.embed, Plan.paint, padded]
  rfl

theorem cleanBit (P : Plan r k O) (d : ℕ) (Q : Type) [Fintype Q] (W : O → Shape r)
    (n q : ℕ) [Fact q.Prime] (t : P.HonestTable W n) (j : P.J) :
  inr (act q (action r (padded d Q P).m n) ((padded d Q P).paint W n t)
        (inl (Tag.Bits.originalMark (ZMod 2) _ Three j))) =
  (inr (act q (action r P.m n) (P.paint W n t)
        (inl (Tag.Bits.originalMark (ZMod 2) _ Three j))) : P.Element n q) := by
  simp only [Plan.paint,padded]
  rfl

theorem assignedGround (P : Plan r k O) (d : ℕ) (Q : Type) [Fintype Q] (W : O → Shape r)
    (n q : ℕ) [Fact q.Prime] (t : P.HonestTable W n) (u : (padded d Q P).Auxiliary n q) (g : Ground r) :
    (padded d Q P).assignment W n q t u (.inl (some (.inl g))) =
    P.embed W n q t (ground r g,1) :=
    ((padded d Q P).assign_motion W n q t u g).trans (cleanEmbed P d Q W n q t g)

theorem assignedBit (P : Plan r k O) (d : ℕ) (Q : Type) [Fintype Q] (W : O → Shape r)
    (n q : ℕ) [Fact q.Prime] (t : P.HonestTable W n) (u : (padded d Q P).Auxiliary n q) (j : P.J) :
    (padded d Q P).assignment W n q t u (.inl (some (.inr (.inl j)))) =
      inr (act q (action r P.m n) (P.paint W n t)
        (inl (Tag.Bits.originalMark (ZMod 2) _ Three j))) :=
    (assignBit (padded d Q P) W n q t u j).trans (cleanBit P d Q W n q t j)

attribute [local irreducible] time
theorem assign (a : Native r J H) :
    (A.pad B i).assignment V M p f (A.aux B i V M p f T) (.inl (translate (B.e i) a)) =
      model B i V M p f T a := by
  let P := padded A.time (Aux r J H) (B.plan i)
  let Y := A.aux B i V M p f T
  rcases a with _|g|j|⟨a,(h|l)|u⟩
  · exact P.assign_mark V M p f Y
  · rw [show translate (H:=H) (B.e i) (some (.inl g)) = some (.inl g) by rfl]
    exact (assignedGround (B.plan i) A.time (Aux r J H) V M p f Y g).trans
      (eval_chart B i V M p f T g).symm
  · rw [show translate (r:=r) (H:=H) (B.e i) (some (.inr (.inl j))) = some (.inr (.inl (B.e i j))) by rfl]
    exact (assignedBit (B.plan i) A.time (Aux r J H) V M p f Y (B.e i j)).trans
      (eval_bit B i V M p f T j).symm
  · exact P.assign_aux V M p f Y (a,.inl (.inl h))
  · exact P.assign_aux V M p f Y (a,.inl (.inr l))
  · exact P.assign_aux V M p f Y (a,.inr u)

theorem values :
    (A.roster B).values i V M p f (A.aux B i V M p f T) =
      fun j : Slot (Outer r J H) => specialize (outer B i V M p f T) (tag _ j) :=
  funext fun j => (A.assign B i V M p f T (keyName j)).trans
    ((evaluate_eq (outer B i V M p f T) _).trans
      (congrArg (specialize (outer B i V M p f T)) (value_key j)))

theorem image (a : Mover r J H) :
    (A.roster B).image i V M p f (A.aux B i V M p f T) a =
      model B i V M p f T (move a) := by
  cases a with
  | inl d => exact A.assign B i V M p f T d
  | inr u =>
    have h : (A.roster B).move (.inr u) i = translate (B.e i) (move (.inr u)) := by
      change reserveName A.time (H ⊕ Key (Outer r J H)) (B.plan i) u.val = _
      rw [reserveName,dif_pos u.property]
      rfl
    unfold Plan.Roster.image
    rw [h]
    exact A.assign B i V M p f T _

theorem pass_at {X : Type} (P : Plan r k O) (W : O → Shape r)
    (n q : ℕ) [Fact q.Prime] (t : P.HonestTable W n) (u : P.Auxiliary n q)
    (φ : X → P.Element n q) (e : X → P.Native)
    (he : ∀ a, P.assignment W n q t u (.inl (e a)) = φ a)
    (x : Test X)
    (hx : DualHonest (lin q (action r P.m n) P.J)
      (marked q (action r P.m n) P.J) φ x) :
    P.passes W n q t u (promote P.m (send e x)) := by
  rw [promote_send]
  exact send_honest _ _ _ _ _ he x hx

theorem honest (h : A.Valid B i V M p f T) :
    (A.roster B).Honest i V M p f (A.aux B i V M p f T) := by
  constructor
  · intro j
    rw [A.values B i V M p f T]
    exact (center FreeGroup.of j).map (specialize (outer B i V M p f T))
  · intro a j s
    rw [A.values B i V M p f T,A.image B i V M p f T a]
    unfold model
    rw [evaluate_eq]
    exact specialize_rewrite (outer B i V M p f T) a j s
  · intro x
    change (A.pad B i).passes V M p f (A.aux B i V M p f T)
      (promote _ (send (translate (B.e i)) (A.extra x)))
    exact pass_at (A.pad B i) V M p f (A.aux B i V M p f T)
      (model B i V M p f T) (translate (B.e i))
      (A.assign B i V M p f T) (A.extra x) (h x)

theorem all_pass (ℓ : ℕ) (h : A.Valid B i V M p f T) :
    ∃ y : (A.pad B i).Auxiliary M p,
      (∀ z, (A.pad B i).passes V M p f y ((A.presentation B ℓ).v i z)) ∧
      (A.pad B i).Anchored V M p f y ((A.presentation B ℓ).name i) :=
  ⟨A.aux B i V M p f T,
   (A.roster B).honest i V M p f _ (A.honest B i V M p f T h),
   A.anchored B i V M p f T⟩

end System
end LinearTest.Hon


