import LinearTest.BitLimit

/-!
# Transport of all mask profiles between unequal finite domains (P §5)

A map in each direction suffices. The maps may be many-to-one and
need not be inverses. In each direction we count signal discrepancies
and take the largest shift discrepancy over the common framed group.
There is no union bound over that group or over the set of masks.
-/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv Parity Finset Filter
open scoped BigOperators Classical Topology

variable {M J X Ω B : Type} [CommGroup B] [Fintype B] {p : ℕ} [Fact p.Prime]

section Edge
variable (P Q : Patch Ω B p) (j : Fin P.size → Fin Q.size)

def shiftDefect : ℕ := univ.sup (fun a : B => ham (Q.τ a ∘ j) (j ∘ P.τ a))

def edgeError : ℝ :=
  ((ham (Q.g ∘ j) P.g + shiftDefect P Q j : ℕ) : ℝ) / P.size

theorem edge_nonneg : 0 ≤ edgeError P Q j := by unfold edgeError; positivity

private def exactQuery (Q : Patch Ω B p) (t : List (B × Bool)) :=
  t.map (fun a => (a.1,a.2,Q.τ (a.1⁻¹)))

omit [Fintype B] in
private theorem exactObserved (Q : Patch Ω B p) (t : List (B × Bool)) :
    observed Q.g (exactQuery Q t) = mask (pull _ Q.τ) t Q.g := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨u,b⟩
    rw [show exactQuery Q ((u,b)::t) = (u,b,Q.τ u⁻¹) :: exactQuery Q t from rfl,
      observed,ih,mask_cons]
    rfl

theorem sig_pull {n : ℕ} {δ : ℝ} (hsize : 0 < P.size) (hd : δ * P.size ≤ P.d)
    (hC : Invariant (pull _ P.τ) P.code) (hm : Minimum P.code P.d) (hg : P.g ∈ P.code)
    (hs : 2^n * edgeError P Q j < δ) (t : List (B × Bool)) (ht : sig n Q t) : sig n P t := by
  obtain ⟨hl,hz⟩ := ht
  refine ⟨hl,zero_of_small hC hm hg ?_⟩
  have hb := pullback_bound j Q.g P.g P.τ (exactQuery Q t) (shiftDefect P Q j) (by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact le_sup (s := univ) (f := fun a => ham (Q.τ a ∘ j) (j ∘ P.τ a)) (mem_univ a.1⁻¹))
  have hpat : pattern (exactQuery Q t) = t := by
    simp [pattern,exactQuery,Function.comp_def]
  rw [hpat,exactObserved,hz,show (0 : Fin Q.size → ZMod p) ∘ j = 0 by rfl,
    ham_symm,show (exactQuery Q t).length = t.length from List.length_map _] at hb
  have hN : 0 < (P.size : ℝ) := by exact_mod_cast hsize
  rw [edgeError,← mul_div_assoc,div_lt_iff₀ hN] at hs
  have hh : 2^n * (ham (Q.g ∘ j) P.g + shiftDefect P Q j) < P.d := by
    exact_mod_cast hs.trans_le hd
  exact lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hb
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)) hh))

end Edge

abbrev Links (D : X → Patch Ω B p) :=
  ∀ x y : X, Fin (D x).size → Fin (D y).size

variable (n : ℕ) (D : X → Patch Ω B p) (Y : M → Perm X) (F : Links D)
    (q : Probe M J) {δ : ℝ}

def pathError (x : X) : ℝ :=
  ∑ i, let y := target Y q x i
       edgeError (D x) (D y) (F x y) + edgeError (D y) (D x) (F y x)

theorem path_nonneg (x : X) : 0 ≤ pathError D Y F q x :=
  sum_nonneg fun _ _ => add_nonneg (edge_nonneg _ _ _) (edge_nonneg _ _ _)

variable (hsize : ∀ x, 0 < (D x).size) (hrel : ∀ x, δ * (D x).size ≤ (D x).d)
  (hC : ∀ x, Invariant (pull _ (D x).τ) (D x).code)
  (hmin : ∀ x, Minimum (D x).code (D x).d) (hg : ∀ x, (D x).g ∈ (D x).code)

include hsize hrel hC hmin hg

theorem mismatch_bound (x : X) :
    δ * mismatch n D Y q x ≤ 2^n * pathError D Y F q x := by
  have hpow : 0 ≤ (2:ℝ)^n := by positivity
  unfold mismatch
  split
  · rw [mul_zero]
    exact mul_nonneg hpow (path_nonneg D Y F q x)
  next h =>
    rw [mul_one]
    by_contra! he
    apply h
    intro i
    let y := target Y q x i
    have hu : edgeError (D x) (D y) (F x y) + edgeError (D y) (D x) (F y x) ≤
        pathError D Y F q x :=
      single_le_sum (f := fun j => let z := target Y q x j
        edgeError (D x) (D z) (F x z) + edgeError (D z) (D x) (F z x))
        (fun _ _ => add_nonneg (edge_nonneg _ _ _) (edge_nonneg _ _ _)) (mem_univ i)
    funext t
    apply propext
    exact ⟨sig_pull _ _ (F x y) (hsize x) (hrel x) (hC x) (hmin x) (hg x)
      ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (edge_nonneg _ _ _)).trans hu)
        hpow).trans_lt he) t,
      sig_pull _ _ (F y x) (hsize y) (hrel y) (hC y) (hmin y) (hg y)
      ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (edge_nonneg _ _ _)).trans hu)
        hpow).trans_lt he) t⟩

theorem discrepancy_bound [Fintype X] :
    δ * (𝔼 x, mismatch n D Y q x) ≤ 2^n * (𝔼 x, pathError D Y F q x) := by
  rw [mul_expect,mul_expect]
  exact expect_le_expect fun x _ => mismatch_bound n D Y F q hsize hrel hC hmin hg x

end LinearTest.BitGame

namespace LinearTest.BitGame
open Character Equiv Parity Finset Filter
open scoped BigOperators Classical Topology


variable {M J E R T X A B : ℕ → Type}
  [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] [∀ i, Fintype (T i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, CommGroup (B i)] [∀ i, Fintype (B i)]
  {r : ∀ i, A i → ℕ} {p : ℕ} [Fact p.Prime] {δ C c : ℝ} {l : Filter ℕ}

theorem sequence_repaired (n : ℕ)
    (D : ∀ i, X i → Patch (Atom.Pt (r i)) (B i) p)
    (Y : ∀ i, M i → Perm (X i)) (label : ∀ i, J i → X i → B i)
    (S : ∀ i, Name (M i) (J i) (E i) → Perm (Atom.Pt (r i)))
    (f : ∀ i, A i → ZMod p) (useRaw : ∀ i, Test.W (Name (M i) (J i) (E i)) → Bool)
    (Q : ∀ i, R i → Probe (M i) (J i)) (v : ∀ i, T i → Test (Name (M i) (J i) (E i)))
    (hB : ∀ i, ∀ a : B i, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hCov : ∀ i, Coverage (D i) C)
    (hsize : ∀ i x, 0 < (D i x).size) (hrel : ∀ i x, δ * (D i x).size ≤ (D i x).d)
    (hC : ∀ i x, Invariant (pull _ (D i x).τ) (D i x).code)
    (hmin : ∀ i x, Minimum (D i x).code (D i x).d)
    (hg : ∀ i x, (D i x).g ∈ (D i x).code) (hne : ∀ i x, (D i x).g ≠ 0)
    (hk : ∀ i a, (Q i a).k ≤ n) (hdom : ∀ i, Dominates p (Q i) (v i) c)
    (hp : Tendsto (fun i => 𝔼 z, Test.pointLoss (useRaw i) (S i) (f i) (v i z)) l (𝓝 0))
    (hr : Tendsto (fun i => repairMean (D i) (f i)) l (𝓝 0))
    (ht : Tendsto (fun i => 𝔼 a, displacement (D i) (Y i) (label i) (S i) (Q i a)) l (𝓝 0))
    (F : ∀ i, Links (D i))
    (hpairs : Tendsto (fun i => 𝔼 a, 𝔼 x, pathError (D i) (Y i) (F i) (Q i a) x) l (𝓝 0)) :
    Tendsto (fun i => 𝔼 a, 𝔼 x, reject (Y i) (table n (D i) (label i)) (Q i a) x) l (𝓝 0) := by
  apply sequence n D Y label S f useRaw Q v hB h2 hd hd' hCov hsize hrel hC hmin hg hne hk hdom hp hr ht
  have hlim := (hpairs.const_mul ((2:ℝ)^n)).div_const δ
  simp only [mul_zero,zero_div] at hlim
  refine squeeze_zero (fun i => expect_nonneg fun a _ => expect_nonneg fun x _ => ?_)
    (fun i => ?_) hlim
  · unfold mismatch
    split <;> norm_num
  · rw [le_div_iff₀ hd,mul_comm,mul_expect,mul_expect]
    exact expect_le_expect fun a _ => discrepancy_bound n (D i) (Y i) (F i) (Q i a)
      (hsize i) (hrel i) (hC i) (hmin i) (hg i)

end LinearTest.BitGame
