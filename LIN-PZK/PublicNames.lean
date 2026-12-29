import Advance.CanonGeneral
import Mathlib.Data.Nat.Log

/-!
# Public names for a canonical implementation

The canonical sampler names each row by a representative tape and each
variable by a representative tape-port pair. The latter name is global:
the same variable can appear at different ports or in different rows.
Below the two maps are constructed independently and are injective. Their
Cartesian product therefore preserves question pairs that have no incidence.
-/
noncomputable section
namespace PZK
open LinearTest.Game LinearTest.Canon
open scoped Classical

structure PublicNames (S : Sampler) (G : LCS) (d : SameDraw S.game G PUnit PUnit) where
  row : Fin G.rows → Fin (2^S.tape)
  col : Fin G.vars → Fin (4*2^S.tape)
  row_inj : Function.Injective row
  col_inj : Function.Injective col
  draw : ∀ t, row (G.draw (d.e (t,PUnit.unit)).1) = S.game.draw t
  arity : ∀ r, G.arity r = S.game.arity (row r)
  rhs : ∀ r, G.rhs r = S.game.rhs (row r)
  port : ∀ r i, col (G.port r i) = S.game.port (row r) (Fin.cast (arity r) i)
  tape : S.tape = G.tape

private theorem descend {A B C : Type*} (f : A → B) (g : A → C)
    (hs : Function.Surjective f) (he : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ p : B → C, Function.Injective p ∧ ∀ i, p (f i) = g i := by
  choose k hk using hs
  refine ⟨g ∘ k, ?_, ?_⟩
  · intro i j h
    exact (hk i).symm.trans (((he _ _).mpr h).trans (hk j))
  · exact fun i => (he _ _).mp (hk (f i))

private theorem ports_match (U : LCS) {r s : Fin U.rows} (h : r = s)
    {i : Fin (U.arity r)} {j : Fin (U.arity s)} (hi : i.val = j.val) :
    U.port r i = U.port s j := by
  subst s
  rw [Fin.ext hi]

/-- No choice of enumeration, row conventions or labels is assumed. Only
the identifications of rows and variables on sampled incidences are used. -/
theorem public_names (S : Sampler) (G : LCS) (d : SameDraw S.game G PUnit PUnit)
    (hg : Function.Surjective G.draw) (cov : ∀ v, ∃ r i, G.port r i = v) :
    Nonempty (PublicNames S G d) := by
  let T := Fin S.tape → Bool
  let rowAt (t : T) := G.draw (d.e (t,PUnit.unit)).1
  have hr : Function.Surjective rowAt := by
    intro r
    obtain ⟨b,rfl⟩ := hg r
    obtain ⟨⟨t,_⟩,ht⟩ := d.e.surjective (b,PUnit.unit)
    exact ⟨t,congrArg (fun p => G.draw p.1) ht⟩
  obtain ⟨row,hrow,hdraw⟩ := descend rowAt S.game.draw hr (fun t u =>
    (d.alias (t,PUnit.unit) (u,PUnit.unit)).symm)
  let I := Σ t : T, Fin (S.game.arity (S.game.draw t))
  let atG (p : I) := G.port (rowAt p.1) (Fin.cast (d.arity (p.1,PUnit.unit)) p.2)
  let atS (p : I) := S.game.port (S.game.draw p.1) p.2
  have hv : Function.Surjective atG := by
    intro v
    obtain ⟨r,i,rfl⟩ := cov v
    obtain ⟨t,rfl⟩ := hr r
    exact ⟨⟨t,Fin.cast (d.arity (t,PUnit.unit)).symm i⟩,rfl⟩
  obtain ⟨col,hcol,hport⟩ := descend atG atS hv
    (fun p q => (d.port (p.1,PUnit.unit) (q.1,PUnit.unit) p.2 q.2).symm)
  have ha (r : Fin G.rows) : G.arity r = S.game.arity (row r) := by
    obtain ⟨t,rfl⟩ := hr r
    rw [hdraw]
    exact (d.arity (t,PUnit.unit)).symm
  refine ⟨⟨row,col,hrow,hcol,hdraw,ha,?_,?_,?_⟩⟩
  · intro r
    obtain ⟨t,rfl⟩ := hr r
    rw [hdraw]
    exact (d.rhs (t,PUnit.unit)).symm
  · intro r i
    obtain ⟨t,rfl⟩ := hr r
    let j := Fin.cast (d.arity (t,PUnit.unit)).symm i
    exact (hport ⟨t,j⟩).trans (ports_match S.game (hdraw t).symm rfl)
  · have he := Fintype.card_congr d.e
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_punit,mul_one] at he
    exact (Nat.pow_right_injective (by decide : 1 < (2:ℕ))) he

namespace PublicNames
variable {S : Sampler} {G : LCS} {d : SameDraw S.game G PUnit PUnit}
variable (e : PublicNames S G d)
include e

theorem row_range (hg : Function.Surjective G.draw) : Set.range e.row = Set.range S.game.draw := by
  apply Set.Subset.antisymm
  · rintro _ ⟨r,rfl⟩
    obtain ⟨b,rfl⟩ := hg r
    obtain ⟨⟨t,_⟩,ht⟩ := d.e.surjective (b,PUnit.unit)
    exact ⟨t,(e.draw t).symm.trans (congrArg (fun p => e.row (G.draw p.1)) ht)⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_, e.draw t⟩

/-- The same canonical row and variable can be combined in either order. -/
theorem pair_inj : Function.Injective
    (fun p : Fin G.rows × Fin G.vars => (e.row p.1,e.col p.2)) :=
  fun _ _ he => Prod.ext (e.row_inj (congrArg Prod.fst he)) (e.col_inj (congrArg Prod.snd he))

theorem incidence (r : Fin G.rows) (v : Fin G.vars) (i : Fin (G.arity r)) :
    S.game.port (e.row r) (Fin.cast (e.arity r) i) = e.col v ↔ G.port r i = v := by
  rw [← e.port, e.col_inj.eq_iff]

theorem outside (r : Fin G.rows) (v : Fin G.vars) :
    e.col v ∉ Set.range (S.game.port (e.row r)) ↔ v ∉ Set.range (G.port r) := by
  apply not_congr
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨Fin.cast (e.arity r).symm j,(e.incidence _ _ _).mp hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨_, (e.incidence _ _ i).mpr hi⟩

theorem col_range (hg : Function.Surjective G.draw) (cov : ∀ v, ∃ r i, G.port r i = v) :
    Set.range e.col =
      {v | ∃ t i, S.game.port (S.game.draw t) i = v} := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨r,i,rfl⟩ := cov u
    have hr : e.row r ∈ Set.range S.game.draw := by
      rw [← e.row_range hg]
      exact Set.mem_range_self r
    obtain ⟨t,ht⟩ := hr
    exact ⟨t, Fin.cast ((e.arity r).trans (congrArg S.game.arity ht.symm)) i,
      (ports_match S.game ht (j := Fin.cast (e.arity r) i) rfl).trans (e.port r i).symm⟩
  · rintro ⟨t,i,rfl⟩
    let r := G.draw (d.e (t,PUnit.unit)).1
    let j := Fin.cast (d.arity (t,PUnit.unit)) i
    exact ⟨G.port r j, (e.port r j).trans (ports_match S.game (e.draw t) rfl)⟩

/-- Pairing the two ranges is independent of whether the variable lies in the row. -/
theorem all_pairs (hg : Function.Surjective G.draw) (cov : ∀ v, ∃ r i, G.port r i = v)
    (r : Fin S.game.rows) (v : Fin S.game.vars)
    (hr : r ∈ Set.range S.game.draw)
    (hv : ∃ t i, S.game.port (S.game.draw t) i = v) :
    ∃! p : Fin G.rows × Fin G.vars, (e.row p.1, e.col p.2) = (r,v) := by
  rw [← e.row_range hg] at hr
  have hv' : v ∈ Set.range e.col := by rw [e.col_range hg cov]; exact hv
  obtain ⟨q,rfl⟩ := hr
  obtain ⟨u,rfl⟩ := hv'
  exact ⟨(q,u),rfl,fun p he => e.pair_inj he⟩

theorem widths :
    Nat.clog 2 G.rows ≤ S.tape ∧ Nat.clog 2 G.vars ≤ S.tape + 2 := by
  have hr := Fintype.card_le_of_injective e.row e.row_inj
  have hc := Fintype.card_le_of_injective e.col e.col_inj
  simp only [Fintype.card_fin] at hr hc
  constructor
  · exact (Nat.le_pow_iff_clog_le (by decide : 1 < (2:ℕ))).mp hr
  · apply (Nat.le_pow_iff_clog_le (by decide : 1 < (2:ℕ))).mp
    rw [pow_add,mul_comm]
    exact hc

omit e in
theorem canonical_widths (S : Sampler) :
    Nat.clog 2 S.game.rows = S.tape ∧ Nat.clog 2 S.game.vars = S.tape + 2 := by
  refine ⟨Nat.clog_pow 2 _ (by decide), ?_⟩
  change Nat.clog 2 (4 * 2^S.tape) = _
  rw [show 4*2^S.tape = 2^(S.tape+2) by rw [pow_add,mul_comm]; rfl,
    Nat.clog_pow 2 _ (by decide)]

end PublicNames
end PZK
