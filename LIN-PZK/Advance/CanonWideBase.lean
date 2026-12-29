import Advance.CanonModels

/-! General computable finite string questions. The field width can
depend on the input. All ports of the announced arity have distinct
names. No condition is imposed on unused positions. -/
namespace LinearTest.Canon
namespace General

structure Sampler where
  tape : ℕ
  width : ℕ
  name : ℕ → List ℕ
  label : ℕ → ℕ → List ℕ
  arity : ℕ → ℕ
  rhs : ℕ → Bool
  bounded : ∀ i, i < 2^tape → 0 < arity i ∧ arity i ≤ width
  coherent : ∀ i j, i < 2^tape → j < 2^tape → name i = name j →
    arity i = arity j ∧ rhs i = rhs j ∧ ∀ a, a < arity i → label i a = label j a
  distinct : ∀ i, i < 2^tape → ∀ a b, a < arity i → b < arity i →
    label i a = label i b → a = b

structure Effective {X : Type} [Primcodable X] (F : X → Sampler) : Prop where
  tape : Computable fun x => (F x).tape
  width : Computable fun x => (F x).width
  name : Computable fun p : X × ℕ => (F p.1).name p.2
  label : Computable fun p : X × ℕ × ℕ => (F p.1).label p.2.1 p.2.2
  arity : Computable fun p : X × ℕ => (F p.1).arity p.2
  rhs : Computable fun p : X × ℕ => (F p.1).rhs p.2

structure Models (S : Sampler) (G : Game.LCS) where
  J : Type
  K : Type
  jFin : Fintype J
  kFin : Fintype K
  jPos : Nonempty J
  kPos : Nonempty K
  e : ((Fin S.tape → Bool) × J) ≃ ((Fin G.tape → Bool) × K)
  row : ∀ t u, S.name (Flat.bitsEquiv _ t.1).val = S.name (Flat.bitsEquiv _ u.1).val ↔
    G.draw (e t).1 = G.draw (e u).1
  arity : ∀ t, S.arity (Flat.bitsEquiv _ t.1).val = G.arity (G.draw (e t).1)
  rhs : ∀ t, S.rhs (Flat.bitsEquiv _ t.1).val = G.rhs (G.draw (e t).1)
  port : ∀ t u (i : Fin (G.arity (G.draw (e t).1))) (j : Fin (G.arity (G.draw (e u).1))),
    S.label (Flat.bitsEquiv _ t.1).val i.val = S.label (Flat.bitsEquiv _ u.1).val j.val ↔
      G.port (G.draw (e t).1) i = G.port (G.draw (e u).1) j

end General

def Sampler.expand (S : Sampler) : General.Sampler where
  tape := S.tape
  width := 4
  name := S.name
  label := S.label
  arity i := if S.single i then 1 else 4
  rhs := S.rhs
  bounded i _ := by split <;> decide
  coherent i j hi hj h := by
    obtain ⟨ha,hr,hp⟩ := S.coherent i j hi hj h
    refine ⟨by rw [ha],hr,fun a ha => hp a ?_⟩
    split at ha <;> omega
  distinct i hi a b ha hb h := by
    cases hs : S.single i with
    | false =>
      simp only [hs,Bool.false_eq_true,if_false] at ha hb
      exact S.distinct i hi hs a b ha hb h
    | true =>
      simp only [hs,if_true] at ha hb
      omega

theorem Effective.expand {X : Type} [Primcodable X] {F : X → Sampler} (h : Effective F) :
    General.Effective (fun x => (F x).expand) where
  tape := h.tape.to_comp
  width := Computable.const 4
  name := h.name.to_comp
  label := h.label.to_comp
  arity := (Primrec.ite (Primrec.eq.comp h.single (Primrec.const true))
    (Primrec.const 1) (Primrec.const 4)).to_comp
  rhs := h.rhs.to_comp

def Models.expand {S : Sampler} {G : Game.LCS} (h : Models S G) : General.Models S.expand G where
  J := PUnit
  K := Fin 2 → Bool
  jFin := inferInstance
  kFin := inferInstance
  jPos := inferInstance
  kPos := inferInstance
  e := (Equiv.prodPUnit _).trans h.e
  row t u := h.row t.1 u.1
  arity t := h.arity t.1
  rhs t := h.rhs t.1
  port t u := h.port t.1 u.1

end LinearTest.Canon
