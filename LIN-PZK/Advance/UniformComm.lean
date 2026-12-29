import Recovery.Ordinary
import Recovery.HonReadout
/-! A countable uniform form of the actual external commutator conclusion.
The maximizing label may change at every index. Missing labels at small
thresholds are handled by one covered sequence, supplied below for the roster. -/
noncomputable section
namespace LinearTest.Recovery
open Draw Draw.Plan Draw.Plan.Presentation Filter Finset Framing ChartsRecovery
open Test Words BitGame BitGame.ExternalPorts Parity Atom
open scoped Classical Topology Matrix BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000
attribute [local irreducible] Hon.System.time Hon.System.span

variable {r k L p : ℕ} {O : Type} {P : ℕ → Plan r k O} (D : Presentation P L)

/-- Pointwise coverage of a native letter at price at most n. -/
def Eligible (n i : ℕ) (j : (P i).Native) : Prop :=
  used (D.u i) ((P i).remaining (D.v i)) (.inl j) ∧
    ∀ x : Bits 4, ∀ f : W (P i).Alphabet → ℝ, (∀ w, 0 ≤ f w) →
    f (rel [(Sum.inl (D.name i (Draw.choose x)),true),(.inl j,true)]
      [(.inl j,true),(.inl (D.name i (Draw.choose x)),true)]) ≤ n * rawMean (D.v i) f

theorem eligible_mono {n m i : ℕ} (h : n ≤ m) {j : (P i).Native}
    (hj : Eligible D n i j) : Eligible D m i j := by
  refine ⟨hj.1, fun x f hf => (hj.2 x f hf).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) ?_)⟩
  apply expect_nonneg
  intro z _
  cases D.v i z <;> first | exact le_rfl | exact hf _

theorem eligible_iff (j : ∀ i, (P i).Native) :
    (∃ n, ∀ i, Eligible D n i (j i)) ↔
    (∀ i, used (D.u i) ((P i).remaining (D.v i)) (.inl (j i))) ∧
    (∀ a ∈ Set.range Draw.choose,
      Commutes D.v (fun i => .inl (D.name i a)) (fun i => .inl (j i))) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨fun i => (h i).1, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨n,fun i => (h i).2 x⟩
  · rintro ⟨hu,hc⟩
    have he := fun x => hc (Draw.choose x) ⟨x,rfl⟩
    unfold Commutes Covered at he
    choose C hC using he
    obtain ⟨x,_,hx⟩ := univ.exists_max_image C univ_nonempty
    obtain ⟨n,hn⟩ := exists_nat_ge (C x)
    refine ⟨n,fun i => ⟨hu i, fun z f hf => (hC z i f hf).trans
      (mul_le_mul_of_nonneg_right ((hx z (mem_univ _)).trans hn) ?_)⟩⟩
    apply expect_nonneg
    intro y _
    cases D.v i y <;> first | exact le_rfl | exact hf _

def HasAnchor : Prop := ∃ n, ∃ j : ∀ i, (P i).Native, ∀ i, Eligible D n i (j i)

theorem anchor_along (h : HasAnchor D) (e : ℕ → ℕ) : HasAnchor (D.along e) := by
  obtain ⟨n,j,hj⟩ := h
  exact ⟨n,fun i => j (e i),fun i => hj (e i)⟩

theorem roster_anchor {J H : Type} [Fintype J] [Fintype H] (A : Hon.System r k J H)
    (B : Hon.Family r k O J) (ℓ : ℕ) (ha : A.ExternalSplit) :
    HasAnchor (A.presentation B ℓ) := by
  let g : Ground r := .inl (fun _ => false)
  let j : ∀ i, (A.pad B i).Native := fun _ => some (.inl g)
  obtain ⟨n,hn⟩ := (eligible_iff (A.presentation B ℓ) j).mpr
    ⟨fun i => A.every B ℓ i _, A.external_chart B ℓ ha g⟩
  exact ⟨n,j,hn⟩

variable [Fact p.Prime] {l : Filter ℕ} {R : MatrixData P p}
  {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}

def commError {Q : Plan r k O} (T : Q.Points p) (a : Q.Native × GroupAt Q.m) :=
  disagreement (T.external a.2 * T.native a.1) (T.native a.1 * T.external a.2)

theorem uniform_comm (ha : HasAnchor D) (h : D.Readout R l S d) (n : ℕ) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i j, Eligible D n i j →
      ∀ s, commError (S i) (j,s) ≤ b i := by
  obtain ⟨m,j,hj⟩ := ha
  let I (i : ℕ) := (P i).Native × GroupAt (P i).m
  let U (i : ℕ) : Finset (I i) := univ.filter fun a => Eligible D (n+m) i a.1
  have hu (i : ℕ) : (U i).Nonempty :=
    ⟨(j i,1),mem_filter.mpr ⟨mem_univ _,eligible_mono D (Nat.le_add_left m n) (hj i)⟩⟩
  choose a ha' hmax using fun i => (U i).exists_max_image (commError (S i)) (hu i)
  have H := (eligible_iff D (fun i => (a i).1)).mp
    ⟨n+m,fun i => (mem_filter.mp (ha' i)).2⟩
  obtain ⟨b,hb,he⟩ := h.comm _ H.1 H.2
  exact ⟨b,hb,fun i x hx s => (hmax i (x,s) (mem_filter.mpr
    ⟨mem_univ _,eligible_mono D (Nat.le_add_right n m) hx⟩)).trans (he i (a i).2)⟩

end LinearTest.Recovery
