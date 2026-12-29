import LinearTest.BitTransport

/-!
# One profile-based bit table on a finite framed chart (P §5)

The decoder chooses its character before any query. A profile mismatch
is charged once for the query. The remaining losses are the pulled-back
observed mask weight, signal repair and the largest shift error among
this query's occurrences.
-/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv Parity Words Finset
open scoped BigOperators Classical

structure Probe (M J : Type) where
  k : ℕ
  u : Fin k → Test.W M × J
  accept : Bits k → Bool

structure Patch (Ω B : Type) [CommGroup B] (p : ℕ) [Fact p.Prime] where
  size : ℕ
  link : Fin size → Ω
  τ : B →* Perm (Fin size)
  g : Fin size → ZMod p
  code : Submodule (ZMod p) (Fin size → ZMod p)
  d : ℕ

variable {M J E X Ω B A : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]

def sig (n : ℕ) (P : Patch Ω B p) := profile (pull _ P.τ) P.g n

def chooseSign (Q : List (B × Bool) → Prop) : B →* ZMod p :=
  if h : ∃ χ : B →* ZMod p, Compatible Q χ then select _ Q h else 1

theorem chosen [Fintype B] (hB : ∀ a : B, a*a=1) (n : ℕ) (P : Patch Ω B p) (hg : P.g ≠ 0) :
    Compatible (sig n P) (chooseSign (p := p) (sig n P)) := by
  have h := compatible_exists (pull _ P.τ) hB P.g hg n
  change ∃ χ : B →* ZMod p, Compatible (sig n P) χ at h
  rw [chooseSign,dif_pos h]
  exact select_spec _ _ _

def table (n : ℕ) (D : X → Patch Ω B p) (label : J → X → B) (j : J) (x : X) : Bool :=
  readBit (chooseSign (p := p) (sig n (D x))) (label j x)

def target (Y : M → Perm X) (q : Probe M J) (x : X) (i : Fin q.k) : X :=
  (word (Atom.orient Y) (q.u i).1)⁻¹ x

def reject (Y : M → Perm X) (c : J → X → Bool) (q : Probe M J) (x : X) : ℝ :=
  if q.accept (fun i => c (q.u i).2 (target Y q x i)) then 0 else 1

theorem reject_nn (Y : M → Perm X) (c : J → X → Bool) (q : Probe M J) (x : X) :
    0 ≤ reject Y c q x := by unfold reject; split <;> norm_num

def labels (Y : M → Perm X) (label : J → X → B) (q : Probe M J) (x : X) (i : Fin q.k) :=
  label (q.u i).2 (target Y q x i)

def mismatch (n : ℕ) (D : X → Patch Ω B p) (Y : M → Perm X) (q : Probe M J) (x : X) : ℝ :=
  if ∀ i, sig n (D (target Y q x i)) = sig n (D x) then 0 else 1

def repair (P : Patch Ω B p) (f : Ω → ZMod p) : ℝ :=
  (ham (f ∘ P.link) P.g : ℝ) / P.size

variable {r : A → ℕ}
  (n : ℕ) (D : X → Patch (Atom.Pt r) B p) (Y : M → Perm X) (label : J → X → B)
  (S : Name M J E → Perm (Atom.Pt r)) (f : A → ZMod p) (q : Probe M J) (x : X)

def shiftCount : ℕ :=
  univ.sup (fun i => ham (shift S q.u i ∘ (D x).link)
    ((D x).link ∘ (D x).τ ((labels Y label q x i)⁻¹)))

def transport : ℝ := (shiftCount D Y label S q x : ℝ) / (D x).size

def weight (P : Patch (Atom.Pt r) B p) (z : Bits q.k) : ℝ :=
  if q.accept z then 0 else
    (ham (observed (Atom.liftColor r f) (Test.queries S (portsOf E q.u z)) ∘ P.link) 0 : ℝ) / P.size

theorem weight_nn (P : Patch (Atom.Pt r) B p) (z : Bits q.k) : 0 ≤ weight S f q P z := by
  unfold weight
  split <;> positivity

theorem weight_eq (P : Patch (Atom.Pt r) B p) (a : Fin q.k → B) (z : Bits q.k) :
    weight S f q P z =
      (charge P.link (Atom.liftColor r f) a (shift S q.u) q.accept z : ℝ) / P.size := by
  simp only [weight,charge,observed_eq]
  split <;> simp

private theorem normalize {k N d m : ℕ} {c : Bits k → ℕ} {δ : ℝ}
    (hN : 0 < N) (hd : δ * N ≤ d) (h : d ≤ (∑ z, c z) + 2^k*m) :
    δ ≤ 2^k * ((𝔼 z, (c z : ℝ) / N) + (m:ℝ) / N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : (2:ℝ)^k * (𝔼 z, (c z : ℝ) / N) = (∑ z, (c z : ℝ)) / N := by
    rw [sum_div]
    have ht : (2:ℝ)^k = Fintype.card (Bits k) := by simp [bit_card]
    rw [ht,Fintype.card_mul_expect]
  rw [mul_add,he,← mul_div_assoc,← add_div,le_div_iff₀ hn]
  exact hd.trans (by exact_mod_cast h)

theorem local_bound [Fintype B] (hB : ∀ a : B, a*a=1) (h2 : (2 : ZMod p) ≠ 0)
    {δ : ℝ} (hd : δ ≤ 1) (hsize : 0 < (D x).size) (hrel : δ * (D x).size ≤ (D x).d)
    (hC : Invariant (pull _ (D x).τ) (D x).code) (hmin : Minimum (D x).code (D x).d)
    (hg : (D x).g ∈ (D x).code) (hne : (D x).g ≠ 0) (hk : q.k ≤ n) :
    δ * reject Y (table n D label) q x ≤
      2^n * ((𝔼 z, weight S f q (D x) z) + (repair (D x) (Atom.liftColor r f) +
        transport D Y label S q x)) + mismatch n D Y q x := by
  have hn : 0 ≤ 𝔼 z, weight S f q (D x) z := expect_nonneg fun z _ => weight_nn _ _ _ _ _
  have hr : 0 ≤ repair (D x) (Atom.liftColor r f) := by unfold repair; positivity
  have ht : 0 ≤ transport D Y label S q x := by unfold transport; positivity
  unfold mismatch
  split
  next he =>
    rw [add_zero]
    let χ := chooseSign (p := p) (sig n (D x))
    let a := labels Y label q x
    have hz : (fun i => table n D label (q.u i).2 (target Y q x i)) = readBit χ ∘ a := by
      funext i
      rw [table,he]
      rfl
    rw [reject,hz]
    split
    · rw [mul_zero]; positivity
    next ha =>
      rw [mul_one]
      have h := predicate_pullback h2 hC hmin hg χ (chosen hB n (D x) hne) hk
        (D x).link (Atom.liftColor r f) a (shift S q.u) q.accept (shiftCount D Y label S q x)
        (fun i => le_sup (s := univ) (f := fun i => ham (shift S q.u i ∘ (D x).link)
          ((D x).link ∘ (D x).τ ((a i)⁻¹))) (mem_univ i))
      rw [if_neg ha] at h
      apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
        (add_nonneg hn (add_nonneg hr ht)))
      simpa only [weight_eq S f q _ a,repair,transport,Nat.cast_add,add_div] using
        normalize hsize hrel h
  · apply le_add_of_nonneg_of_le (by positivity)
    unfold reject
    split
    · norm_num
    · simpa using hd

end LinearTest.BitGame
