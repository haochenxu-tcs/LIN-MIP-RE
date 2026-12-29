import OriginModel

/-! Chart invariance, cyclic root tables and the complete phase-tag roster
with the identity-fibre signal. -/

noncomputable section
namespace LinearTest.Hon.Origin
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
  PZK.IndexedTape.Structural Panel
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
set_option Elab.async false
set_option linter.unusedSectionVars false

variable {r m M p : ℕ} [Fact p.Prime] {J H V : Type} [Fintype J] [DecidableEq J]
  [Fintype H] (b : J → World r m M → Bool) (T : Three → H → Entry p (action r m M) J)

def Invariant (σ : J → Shape r) : Prop :=
  ∀ (j : J) (g : Ground r) (x : World r m M), b j
    (action r m M (word (Atom.orient (ground r)) (guardWord (σ j) g),1)⁻¹ x) = b j x

theorem bitOrder_valid : Valid b T (bitOrder r 0 J H) := by
  apply valid_raw
  intro j
  simp only [word,Atom.orient,if_true,mul_one,eval_bit]
  rw [← map_mul]
  exact (congrArg inr (square p (action r m M) b j)).trans (map_one _)

theorem bitComm_valid : Valid b T (bitComm r 0 J H) := by
  apply valid_raw
  rintro ⟨j,l⟩
  apply eval_commute
  rw [eval_single,eval_bit,eval_bit]
  exact (diagonal p (action r m M) b j l).map inr

theorem guards_valid (σ : J → Shape r) (hσ : Invariant b σ) :
    Valid b T (guards 0 H σ) := by
  apply valid_raw
  rintro ⟨j,g⟩
  apply eval_commute
  rw [eval_ground,eval_bit]
  exact (conjugate p (action r m M) b _ j (hσ j g)).map inr

theorem basic_valid [Add H] (σ : J → Shape r) (hσ : Invariant b σ)
    (hT : ∀ a h u, T a (h+u) = T a h + T a u) :
    Valid b T (basic 0 p σ H) := by
  unfold basic
  repeat' apply both_valid
  · exact order_valid _ _
  · exact fixed_valid _ _
  · exact colors_valid _ _
  · exact split_valid _ _
  · exact guards_valid _ _ _ hσ
  · exact bitOrder_valid _ _
  · exact bitComm_valid _ _
  · exact additions_valid _ _ hT
  · exact differences_valid _ _

variable [Fintype V] [AddCommGroup V] [Module (ZMod p) V]
  (L : V →ₗ[ZMod p] Entry p (action r m M) J)

theorem wordAt_eval (a : Three) (x : Coord p V) :
    word (Atom.orient (model b (entry L))) (wordAt a x) = inr (panel L a x) := by
  simp only [wordAt,word,Atom.orient,if_true,Bool.false_eq_true,if_false,mul_one,
    eval_root,panel,elem,bracket,map_mul,map_inv,mul_assoc]

theorem tables_valid : Valid b (entry L) (tables r 0 p J V) := by
  apply valid_raw
  rintro ⟨a,x,y⟩
  rw [rel,MarkerWord.append,MarkerWord.append,inv_eval,wordAt_eval,wordAt_eval,wordAt_eval,
    ← map_mul,panel_mul,mul_inv_cancel]

theorem aliases_valid : Valid b (entry L) (aliases r 0 p J V) := by
  apply valid_raw
  rintro ⟨a,x⟩
  rw [rel,MarkerWord.append,inv_eval,eval_single,eval_single,eval_root,eval_root,
    entry_canonical,mul_inv_cancel]

theorem system_valid (σ : J → Shape r) (hσ : Invariant b σ) (R : Relators r J (Coeff p V)) :
    Valid b (entry L) (system 0 p σ V R) := by
  unfold system
  apply both_valid
  · apply both_valid
    · exact basic_valid b _ σ hσ (entry_add L)
    · exact relators_valid b _ R
  · exact both_valid b _ _ _ (tables_valid b L) (aliases_valid b L)

theorem key_eq (j : Slot (Outer r J H)) :
    model b T (keyName j) = specialize (outer b T) (tag _ j) :=
  (evaluate_eq (outer b T) _).trans (congrArg (specialize (outer b T)) (value_key j))

def kept (A : System r 0 J H) : A.Index → Test (Native r J H)
  | .inl j => Time.Structural.source A (.inl j)
  | .inr (.inl x) => Time.Structural.source A (.inr (.inl x))
  | .inr (.inr u) => weaken (A.extra u)

theorem source_valid (A : System r 0 J H) (h : Valid b T A) (c : A.Index) :
    passes b T (kept A c) := by
  rcases c with j|⟨a,j,s⟩|u
  · apply raw_identity
    rw [rel,MarkerWord.append,inv_eval,mul_inv_eq_one]
    simp only [word,Atom.orient,if_true,mul_one,key_eq]
    exact ((center FreeGroup.of j).map (specialize (outer b T))).eq
  · apply raw_identity
    rw [rel,MarkerWord.append,inv_eval,mul_inv_eq_one,rename_eval]
    simp only [word,Atom.orient,if_true,mul_one,key_eq,← mul_assoc]
    rw [model,evaluate_eq]
    cases s
    · exact specialize_rewrite (outer b T) a j false
    · exact specialize_rewrite (outer b T) a j true
  · exact h u

end LinearTest.Hon.Origin
