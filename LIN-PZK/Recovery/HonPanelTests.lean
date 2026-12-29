import Recovery.HonPanel
import Recovery.HonBasic

/-! # Sampling and passing every pair multiplication
The word naming a third coordinate is literally a commutator in the
two corresponding cyclic roots. There are no free central variables.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon.Panel
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J V : Type} [Fintype J]
  {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]

def wordAt (i : Three) (x : Coord p V) : W (Native r J (Coeff p V)) :=
  [(rootName (BitGame.next i) x.2.1,true),(rootName i x.1,true),
    (rootName i (left i x.2.2),true),(rootName (BitGame.next i) (right i x.2.2),true),
    (rootName i (left i x.2.2),false),(rootName (BitGame.next i) (right i x.2.2),false)]

def tables (r k p : ℕ) [Fact p.Prime] (J V : Type) [Fintype V]
    [AddCommGroup V] [Module (ZMod p) V] : System r k J (Coeff p V) :=
  rawList k (fun z : Three × Coord p V × Coord p V =>
    rel (wordAt z.1 z.2.1 ++ wordAt z.1 z.2.2) (wordAt z.1 (mul z.1 z.2.1 z.2.2)))

def aliases (r k p : ℕ) [Fact p.Prime] (J V : Type) [Fintype V]
    [AddCommGroup V] : System r k J (Coeff p V) :=
  rawList k (fun z : Three × Coeff p V => rel (single (rootName z.1 z.2))
    (single (rootName z.1 (canonical z.1 z.2))))

variable [Fintype V] (B : Family r k O J) (i : ℕ) (S : O → Shape r)
  (M : ℕ) (f : (B.plan i).HonestTable S M)
  (L : V →ₗ[ZMod p] Ent (B.plan i) M p)

theorem wordAt_eval (a : Three) (x : Coord p V) :
    word (Atom.orient (model B i S M p f (entry L))) (wordAt a x) = inr (panel L a x) := by
  simp only [wordAt,word,Atom.orient,if_true,Bool.false_eq_true,if_false,mul_one,
    eval_root,panel,elem,bracket,map_mul,map_inv,mul_assoc]

theorem tables_valid : (tables r k p J V).Valid B i S M p f (entry L) := by
  apply valid_raw
  rintro ⟨a,x,y⟩
  rw [rel,MarkerWord.append,MarkerWord.append,inv_eval,wordAt_eval,wordAt_eval,wordAt_eval,
    ← map_mul,panel_mul,mul_inv_cancel]

theorem aliases_valid : (aliases r k p J V).Valid B i S M p f (entry L) := by
  apply valid_raw
  rintro ⟨a,x⟩
  rw [rel,MarkerWord.append,inv_eval,eval_single,eval_single,eval_root,eval_root,
    entry_canonical,mul_inv_cancel]

def system (k p : ℕ) [Fact p.Prime] (σ : J → Shape r)
    (V : Type) [Fintype V] [AddCommGroup V] [Module (ZMod p) V]
    (R : Relators r J (Coeff p V)) : System r k J (Coeff p V) :=
  both (both (basic k p σ (Coeff p V)) (relations k R))
    (both (tables r k p J V) (aliases r k p J V))

theorem system_valid (σ : J → Shape r)
    (hσ : ∀ j, S ((B.plan i).ty (B.e i j,0)) = σ j) (R : Relators r J (Coeff p V)) :
    (system k p σ V R).Valid B i S M p f (entry L) := by
  unfold system
  apply both_valid
  · apply both_valid
    · exact basic_valid B i S M p f _ σ hσ (entry_add L)
    · exact relators_valid B i S M p f _ R
  · exact both_valid _ _ _ _ _ _ _ _ _
      (tables_valid B i S M f L) (aliases_valid B i S M f L)


end LinearTest.Hon.Panel
