import Complexity
import LocalSpec
import TapeBound
import BitCost

/-!
# Bounded searches for canonical question identifiers

The first component is the identifier returned to the verifier. The second
counts the evaluations in a complete scan, charging the lengths of both keys
for each comparison and the unary lengths of indices for bookkeeping.
No inverse of the original row sampler is used.
-/

namespace PZK.Binary
open LinearTest LinearTest.Game Finset

/-- Each read returns one natural-valued intermediate name and its cost. -/
abbrev Reader := ℕ → ℕ × ℕ

private theorem bits_eq {a b : ℕ} : a.bits = b.bits ↔ a = b :=
  ⟨fun h => (val_bits a).symm.trans ((congrArg val h).trans (val_bits b)), congrArg Nat.bits⟩

def scan (r : Reader) (j n : ℕ) : ℕ × ℕ :=
  let q := r j
  (List.range n).foldl (fun s i =>
    let p := r i
    (if p.1.bits = q.1.bits then i else s.1, s.2 + p.2 + p.1.bits.length + q.1.bits.length + i + 1))
    (0,q.2 + j + 1)

theorem scan_succ (r : Reader) (j n : ℕ) :
    scan r j (n+1) =
      (if (r n).1 = (r j).1 then n else (scan r j n).1,
       (scan r j n).2 + (r n).2 + Nat.size (r n).1 + Nat.size (r j).1 + n + 1) := by
  simp only [scan, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, bits_eq,
    Nat.size_eq_bits_len]

/-- Exactly the representative used in the reference canonicalization. -/
theorem scan_rep (r : Reader) (j n : ℕ) :
    (scan r j n).1 = Canon.rep (fun i => [(r i).1]) n j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan_succ, ih]
    cases n with
    | zero => simp [Canon.rep]
    | succ n => simp [Canon.rep, Nat.findGreatest_succ]

theorem scan_cost (r : Reader) (j n B : ℕ) (hr : ∀ i, (r i).2 ≤ B ∧ Nat.size (r i).1 ≤ B) :
    (scan r j n).2 ≤ (n+1) * (3*B+n+j+2) := by
  induction n with
  | zero =>
    change (r j).2 + j + 1 ≤ _
    have := (hr j).1
    omega
  | succ n ih =>
    rw [scan_succ]
    simp only
    obtain ⟨hc,hv⟩ := hr n
    have hq := (hr j).2
    nlinarith


def allCharges (r c : Reader) (N : ℕ) : ℕ :=
  (∑ j ∈ range N, (scan r j N).2) + ∑ j ∈ range (4*N), (scan c j (4*N)).2

theorem allCharges_le (r c : Reader) (N B : ℕ)
    (hr : ∀ i, (r i).2 ≤ B ∧ Nat.size (r i).1 ≤ B)
    (hc : ∀ i, (c i).2 ≤ B ∧ Nat.size (c i).1 ≤ B) :
    allCharges r c N ≤ 5*N*((4*N+1)*(3*B+8*N+2)) := by
  let M := (4*N+1)*(3*B+8*N+2)
  have hsum (s : Reader) (hs : ∀ i, (s i).2 ≤ B ∧ Nat.size (s i).1 ≤ B)
      (n : ℕ) (hn : n ≤ 4*N) : ∑ j ∈ range n, (scan s j n).2 ≤ n*M := by
    have h (i : ℕ) (hi : i ∈ range n) : (scan s i n).2 ≤ M := by
      have := mem_range.mp hi
      exact (scan_cost s i n B hs).trans (Nat.mul_le_mul (by omega) (by omega))
    simpa [nsmul_eq_mul] using (sum_le_card_nsmul _ _ M h)
  unfold allCharges
  exact (Nat.add_le_add (hsum r hr N (by omega)) (hsum c hc (4*N) le_rfl)).trans
    (le_of_eq (by unfold M; ring))

theorem charge_polynomial {M N : Word → ℕ} {cost : Word → ℕ}
    (h : ∀ x, cost x ≤ 5*N x*((4*N x+1)*(3*M x+8*N x+2)))
    (hn : ∃ C D : ℕ, ∀ x, N x ≤ C * (x.length+1)^D)
    (hm : ∃ C D : ℕ, ∀ x, M x ≤ C * (x.length+1)^D) :
    ∃ C D : ℕ, ∀ x, cost x ≤ C * (x.length+1)^D := by
  obtain ⟨K,k,hK⟩ := hn
  obtain ⟨L,l,hL⟩ := hm
  refine ⟨5*K*((4*K+1)*(3*L+8*K+2)),(k+l)*3,fun x => ?_⟩
  let t := (x.length+1)^(k+l)
  have ht : 1 ≤ t := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hn' : N x ≤ K*t := (hK x).trans
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  have hm' : M x ≤ L*t := (hL x).trans
    (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  have h₁ : 4*N x+1 ≤ (4*K+1)*t := by rw [add_mul,one_mul,mul_assoc]; omega
  have h₂ : 3*M x+8*N x+2 ≤ (3*L+8*K+2)*t := by
    rw [add_mul,add_mul,mul_assoc,mul_assoc 8]
    omega
  refine (h x).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 5 hn')
    (Nat.mul_le_mul h₁ h₂)).trans ?_)
  rw [pow_mul]
  change _ ≤ _ * t^3
  exact le_of_eq (by ring)

section Search
variable (T : Table) (G : LCS) (h : ArityFour G)

def nameReader (j : ℕ) : ℕ × ℕ :=
  ((readRow T G h j).name, steps T G h j)

def portReader (i : ℕ) : ℕ × ℕ :=
  let j := i / 4
  let a : Fin 4 := ⟨i%4,Nat.mod_lt _ (by decide)⟩
  ((readRow T G h j).label a, steps T G h j)

def nameSearch (j : ℕ) : ℕ × ℕ :=
  scan (nameReader T G h) j (2^(G.tape+8))

def portSearch (j a : ℕ) : ℕ × ℕ :=
  scan (portReader T G h) (4*j+a) (4*2^(G.tape+8))

/-- One row lookup and four port lookups for every tape, including unused
ports. This is enough to tabulate the entire question distribution. -/
def totalSearch :=
  allCharges (nameReader T G h) (portReader T G h) (2^(G.tape+8))

variable {T G h} {S : Canon.Sampler} (s : Compiled T G h S)
include s

theorem nameSearch_correct (j : ℕ) :
    (nameSearch T G h j).1 = Canon.rep S.name (2^S.tape) j := by
  rw [nameSearch, scan_rep, s.tape, funext s.name]
  rfl

theorem portSearch_correct (j a : ℕ) :
    (portSearch T G h j a).1 = S.columnID j a := by
  have he : S.pairs = fun i => [(portReader T G h i).1] := by
    funext i
    simp only [Canon.Sampler.pairs, s.label, Nat.mod_mod, portReader]
  rw [portSearch, scan_rep, Canon.Sampler.columnID, s.tape, he]

theorem nameSearch_draw (t : Fin S.tape → Bool) :
    (nameSearch T G h (Flat.bitsEquiv _ t).val).1 = (S.game.draw t).val :=
  nameSearch_correct s _

theorem portSearch_port (r : Fin S.game.rows) (i : Fin (S.game.arity r)) :
    (portSearch T G h r.val i.val).1 = (S.game.port r i).val :=
  portSearch_correct s _ _

end Search

theorem search_cost_of_tapes {F : Family} (u : Uniform F)
    (hn : ∃ C D : ℕ, ∀ x, 2 ^ ((F x).tape+8) ≤ C * (x.length+1)^D)
    (T : Table) (h : ∀ x, ArityFour (F x)) :
    ∃ C D : ℕ, ∀ x, totalSearch T (F x) (h x) ≤ C*(x.length+1)^D := by
  obtain ⟨K,k,hK⟩ := readRow_cost u T h
  apply charge_polynomial (N := fun x => 2 ^ ((F x).tape+8))
    (M := fun x => K*(x.length+1)^k) _ hn ⟨K,k,fun _ => le_rfl⟩
  intro x
  apply allCharges_le
  · exact fun i => ⟨(hK x i).1,((hK x i).2 0).2⟩
  · exact fun i => ⟨(hK x (i/4)).1,((hK x (i/4)).2 ⟨i%4, Nat.mod_lt _ (by decide)⟩).1⟩

/-- The bound holds for all inputs, including lengths zero and one. -/
theorem search_cost {F : Family} (u : Uniform F) (hs : Sharp F)
    (T : Table) (h : ∀ x, ArityFour (F x)) :
    ∃ C D : ℕ, ∀ x, totalSearch T (F x) (h x) ≤ C*(x.length+1)^D := by
  obtain ⟨K,hK⟩ := hs.polynomial
  apply search_cost_of_tapes u _ T h
  refine ⟨256*K,1,fun x => ?_⟩
  rw [pow_add, pow_one, mul_assoc, mul_comm _ (2^8)]
  exact Nat.mul_le_mul_left _ (hK x)

end PZK.Binary
