import BlockGame
import Branches
import LinearTest.Operator
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Returning original answers from the sequential measurements

Each original variable is read once per layer. Regrouping the observed
signs proves the original parity rule, and Bob's five question names do
not depend on Alice's row.
-/

noncomputable section
namespace PZK.Shares
open LinearTest LinearTest.Game PZK.Blocks
open scoped Classical BigOperators

def slot {k : ℕ} (i : Fin k) (t : Fin 5) : Fin (5*k) := finProdFinEquiv (t,i)

def collect {k : ℕ} (a : Fin (5*k) → Bool) : Fin k → Bool :=
  fun i => parity (a ∘ slot i)

theorem sign_parity {n : ℕ} (a : Fin n → Bool) :
    Branches.sign (parity a) = Branches.decode a := by
  rw [parity_eq]
  unfold Branches.decode
  induction n with
  | zero => simp [Measurement.parity,Branches.sign]
  | succ n ih =>
    rw [Measurement.parity, Fin.prod_univ_succ, ← ih (fun j => a j.succ)]
    cases a 0 <;> cases Measurement.parity (fun j : Fin n => a j.succ) <;> simp [Branches.sign]

theorem injective_sign : Function.Injective Branches.sign := by
  rintro (_|_) (_|_) <;> simp [Branches.sign] <;> norm_num

theorem grouped {k : ℕ} (a : Fin (5*k) → Bool) :
    Branches.decode (collect a) = Branches.decode a := by
  simp only [Branches.decode,collect,sign_parity]
  rw [Finset.prod_comm, ← Fintype.prod_prod_type (fun p : Fin 5 × Fin k =>
    Branches.sign ((a ∘ slot p.2) p.1))]
  exact Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)

theorem accepts_iff (G : LCS) (r : Fin G.rows) (i : Fin (G.arity r))
    (a : Fin (5 * G.arity r) → Bool) (b : Fin 5 → Bool) :
    accepts (G := G) r i (collect a) (parity b) = true ↔
    Branches.decode a = Branches.sign (G.rhs r) ∧
    Branches.decode b = Branches.decode (a ∘ slot i) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq]
  rw [← injective_sign.eq_iff,sign_parity,grouped]
  apply and_congr_right
  intro _
  rw [eq_comm,← injective_sign.eq_iff,sign_parity,collect,sign_parity]

/-- A question name fixed by the original variable and the layer alone.
For variables outside the original support there is no incidence to
preserve, so the padding question is used. -/
def variableCode (G : LCS) (j : Fin G.vars) (t : Fin 5) : Fin (Fintype.card (Public G)) :=
  if h : Labels.Var.single (G := data G) (j,t) ∈ Set.range (item G)
  then varCode G ⟨_,h⟩ else pin G

theorem name_at (G : LCS) (r : Support G) (i : Fin (G.arity r.val)) (t : Fin 5) :
    singleName G r (slot i t) = Labels.Var.single (G.port r.val i,t) := by
  unfold singleName
  have he := (@finProdFinEquiv 5 (G.arity r.val)).symm_apply_apply (t,i)
  exact congrArg (fun p : Fin 5 × Fin (G.arity r.val) =>
    Labels.Var.single (G := data G) (G.port r.val p.2, p.1)) he

theorem at_port (G : LCS) (r : Support G) (i : Fin (G.arity r.val)) (t : Fin 5) :
    variableCode G (G.port r.val i) t = share G r (slot i t) := by
  have hx : Labels.Var.single (G := data G) (G.port r.val i,t) ∈ Set.range (item G) :=
    ⟨some ⟨r,.inl (slot i t)⟩, name_at G r i t⟩
  unfold variableCode
  rw [dif_pos hx]
  apply decode_inj
  rw [decode_share, name_at, decode, Equiv.symm_apply_apply]

end PZK.Shares
