import DummyAddress

/-!
# A uniform fee for external addresses

Use the same modal shifts for all occurrences of an address. A worst
address on each sheet is admissible in the sequence estimate. This
keeps the resulting upper bound independent of alphabet size.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace PZK.DummyAddress

open LinearTest LinearTest.Hon LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity Finset Path
open Expand.Stage BitGame.ExternalPorts
open scoped Classical Topology BigOperators Matrix
attribute [local irreducible] System.time System.span
attribute [local instance high] LinearTest.Path.Network.pointDecEq
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    {σ : J → Shape r} {P : Relators r J (H r p J)} {C : Lift.Laws (directionMap r p J)}
    {B : Family r k O J} {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {η : ℝ}
    (M : Scheme σ P C B S η)

abbrev Names (n : ℕ) :=
  Addr M n → ∀ A : (M.stage n).Cell, twoCenter (M.N.G.L (M.φ n) A).H

def wire (a : ∀ n, Names M n) : Labels M :=
  fun n j b x => M.basis n j x (a n b x.1.val.val)

def err (n : ℕ) (a : Names M n) (b : Addr M n) (A : (M.stage n).Cell) : ℝ :=
  Path.siteError (Function.Embedding.subtype (· ∈ A.val))
    (move M n b) ((M.N.G.L (M.φ n) A).u (a b A).val)

def raw (n : ℕ) (a : Names M n) (b : Addr M n) :=
  ∑ A : (M.stage n).Cell, ((Fintype.card ((M.stage n).Space A):ℝ) /
    Fintype.card (Pt (S (M.φ n)).dim)) * err M n a b A

theorem site_wire (a : ∀ n, Names M n) (n : ℕ) (j : Packet.Sorts (M.D n).K)
    (b : Addr M n) (x : (M.D n).cnt j) :
    site M (wire M a) n j b x = err M n (a n) b x.1.val.val := by
  unfold site err Scheme.localMove wire
  rw [MulEquiv.symm_apply_apply]

theorem fee_wire (a : ∀ n, Names M n) (n : ℕ) (b : Addr M n) :
    fee M (wire M a) n b ≤ 288 * raw M n (a n) b := by
  simp only [fee,site_wire]
  exact Cut.signal_bound (M.stage n) (M.hue n) M.level (M.deg n) (M.D n).total
    (err M n (a n) b) (fun _ => density_nonneg _) le_rfl

variable {m : ℕ} {ε : ℕ → ℝ} (R : M.Sheets m ε)

def modal (n : ℕ) : Names M (n+m) := fun b =>
  M.N.modeIn M.reg (onBit σ P C B S) R n (moved M R n b)

theorem modal_bound [∀ i, Nonempty (Pt (S i).dim)] (n : ℕ)
    (he : 0 ≤ ε n) (ht : ε n ≤ 1/2) (b : Addr M (n+m))
    (D : Matrix (M.Universe R n) (M.Universe R n) ℂ)
    (hD : D ∈ M.N.algebraAt M.reg (onBit σ P C B S) R n) :
    raw M (n+m) (modal M R n) b ≤
      ε n + 2 * Internal.delta (pointColumns (moved M R n b)) D :=
  M.N.site_packet M.reg (onBit σ P C B S) R n he ht (move M (n+m) b) D
    (by have h := M.admissible_of_mem R n D hD
        unfold Scheme.Admissible at h
        convert h using 1)

private theorem extend {A : ℕ → Type} [∀ i, Nonempty (A i)] (m : ℕ) (a : ∀ i, A (i+m)) :
    ∃ c : ∀ i, A i, ∀ i, c (i+m) = a i := by
  have e (j : ℕ) : ∃ b : A j, ∀ n, ∀ h : n+m = j, h ▸ a n = b := by
    by_cases h : ∃ n, n+m = j
    · obtain ⟨n,rfl⟩ := h
      refine ⟨a n,?_⟩
      intro i hi
      have h' : i = n := Nat.add_right_cancel hi
      subst i
      rfl
    · exact ⟨Classical.arbitrary _, fun i hi => (h ⟨i,hi⟩).elim⟩
  choose c hc using e
  exact ⟨c,fun n => (hc (n+m) n rfl).symm⟩

private theorem of_sq {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hc := h.sqrt
  simpa only [Real.sqrt_sq (hf _),Real.sqrt_zero] using hc

private theorem maxima {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → ℝ) : ∃ b : ∀ i, X i, ∀ i x, f i x ≤ f i (b i) := by
  choose b _hmem hb using fun i => exists_max_image univ (f i) univ_nonempty
  exact ⟨b,fun i x => hb i x (mem_univ x)⟩

variable {ℓ : ℕ}
    {Q : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout Q atTop S d)

include hs in
theorem sequence_bound (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (a : ∀ n, Names M n) (ha : ∀ n, a (n+m) = modal M R n)
    (b : ∀ n, Addr M n) :
    Tendsto (fun n => fee M (wire M a) n (b n)) atTop (𝓝 0) := by
  haveI : ∀ i, Nonempty (Pt (S i).dim) := by
    intro i
    apply Fintype.card_pos_iff.mp
    have h := hs.positive i
    unfold Atom.N at h
    exact_mod_cast h
  obtain ⟨D,hD,hc⟩ := address_fixed M R hs he ht (fun n => b (n+m))
  have hd := of_sq (f := fun n => Internal.delta (pointColumns (moved M R n (b (n+m)))) (D n))
    (fun n => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hc
  have ht' := (ht.add (hd.const_mul 2)).const_mul 288
  simp only [mul_zero,add_zero] at ht'
  refine (tendsto_add_atTop_iff_nat m).mp
    (squeeze_zero' (Eventually.of_forall fun n => fee_nn M (wire M a) _ _) ?_ ht')
  filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn
  refine (fee_wire M a (n+m) (b (n+m))).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [ha]
  exact modal_bound M R n (he n).le hn.le _ (D n) (hD n)

include hs in
theorem addresses :
    ∃ L : Labels M, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n b, fee M L n b ≤ e n := by
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    exact ⟨fun _ _ _ _ => 1,fun _ => 0,tendsto_const_nhds,fun _ b => isEmptyElim b.1⟩
  | inr hJ =>
    haveI : ∀ i, Nonempty (Pt (S i).dim) := by
      intro i
      apply Fintype.card_pos_iff.mp
      have h := hs.positive i
      unfold Atom.N at h
      exact_mod_cast h
    obtain ⟨m,ε,he,ht,⟨R'⟩⟩ :=
      M.N.batch M.reg (onBit σ P C B S) M.surv.1 M.strict.tendsto_atTop
    obtain ⟨a,ha⟩ := extend (A := Names M) m (modal M (m:=m) (ε:=ε) R')
    obtain ⟨b,hb⟩ := maxima (fee M (wire M a))
    exact ⟨wire M a,_,sequence_bound M R' hs he ht a ha b,hb⟩

end PZK.DummyAddress

