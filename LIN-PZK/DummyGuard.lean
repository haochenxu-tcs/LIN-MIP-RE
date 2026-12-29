import Recovery.FrUniform
import Recovery.FrTowerGap

/-!
# Address-independent guard estimates

The structural readout estimates every external letter against a fixed
internal generator. We retain this quantifier when conjugating a bit,
so the bound applies to any chosen label in the external group. In
particular an identity label is read as its actual assigned permutation.
The argument uses no positive lower bound on the dummy access arity.
-/

noncomputable section
namespace PZK.DummyGuard
open LinearTest LinearTest.Draw LinearTest.Test LinearTest.Words LinearTest.BitGame
  LinearTest.BitGame.ExternalPorts LinearTest.ChartsRecovery LinearTest.Hon
  LinearTest.Framing Equiv Filter Finset
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] Hon.System.time Hon.System.span

variable {r k p : ℕ} {O J H : Type}

section
variable {P : Plan r k O} (S : P.Points p)

/-- Inverse action of the translated bit at the external group element g. -/
def site (z : P.J × GroupAt P.m) : Perm (Atom.Pt S.dim) :=
  (S.external z.2 * nativeBit S z.1 * (S.external z.2)⁻¹)⁻¹

theorem site_word (j : P.J) (g : GroupAt P.m) :
    site S (j,g) = (word (Atom.orient (assignment S))
      (up (port P.H [(.inr g,true)] j)))⁻¹ := by
  rw [up_eval,port,MarkerWord.append,inv_eval,MarkerWord.append]
  simp only [moves,List.map_cons,List.map_nil,word,mul_one]
  rfl

theorem translate_site (w : W (Ground r)) (j : P.J) (g : GroupAt P.m) :
    Framing.motion S w *
      (word (Atom.orient (assignment S))
        (up (port P.H (rename Sum.inl w ++ [(.inr g,true)]) j)))⁻¹ =
      site S (j,g) * Framing.motion S w := by
  rw [site_word,up_eval,up_eval,port,port,MarkerWord.append,MarkerWord.append,
    inv_eval,MarkerWord.append,MarkerWord.append,inv_eval]
  have h : moves P.J P.H (rename (Sum.inl : Ground r → Label (Ground r) P.m) w ++
      [(.inr g,true)]) = moves P.J P.H (rename Sum.inl w) ++
        moves P.J P.H [(.inr g,true)] := by simp [moves]
  rw [h,MarkerWord.append,run_moves]
  group

theorem site_gap (j : P.J) (g : GroupAt P.m) (w : W (Ground r)) :
    gap (Framing.motion S w) (site S (j,g)) ≤
    gap (word (Atom.orient (nativeMove S)) w) (nativeBit S j) +
      2 * gap (S.external g) (word (Atom.orient (nativeMove S)) w) := by
  change gap (word (Atom.orient (nativeMove S)) w)⁻¹ _ ≤ _
  rw [gap_inv, gap_reverse (word _ _) (nativeBit S j)]
  exact gap_conj ..

/-- Uniform over the entire site set, without any restriction on the map
from sampled ports to group elements. -/
def Bound (σ : J → Shape r) (e : J ≃ P.J) (b : ℝ) : Prop :=
  ∀ j g t, gap (Framing.motion S (guardWord (σ j) t)) (site S (e j,g)) ≤ b

variable {n : ℕ} (a : Fin n)

theorem site_power (z : P.J × GroupAt P.m) :
    site (Tower.power S a) z = Tower.diag _ n (site S z) := by
  unfold site
  rw [map_inv,map_mul,map_mul,map_inv]
  rfl

theorem gap_power [Nonempty (Atom.Pt S.dim)] (w : W (Ground r)) (z : P.J × GroupAt P.m) :
    gap (Framing.motion (Tower.power S a) w) (site (Tower.power S a) z) ≤
      (n : ℝ) * gap (Framing.motion S w) (site S z) := by
  have h := Tower.distance (Framing.motion S w * site S z) (site S z * Framing.motion S w) n
  rw [map_mul,map_mul] at h
  rw [Tower.motion_eq,site_power]
  exact h

theorem scaled [Nonempty (Atom.Pt S.dim)] {σ : J → Shape r} {e : J ≃ P.J} {b : ℝ}
    (h : Bound S σ e b) : Bound (Tower.power S a) σ e ((n : ℝ) * b) :=
  fun j g t => (gap_power S a _ _).trans
    (mul_le_mul_of_nonneg_left (h j g t) (Nat.cast_nonneg _))

end

variable [Fact p.Prime] [Fintype J] [Fintype H]

section
variable (A : Hon.System r k J H) (B : Hon.Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {M : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d : ℕ → ℝ}
    (hs : (A.presentation B ℓ).Readout M l S d)

include hs in
theorem uniform_external (h : A.ExternalSplit) (w : W (Ground r)) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i g,
      gap ((S i).external g) (word (Atom.orient (nativeMove (S i))) w) ≤ b i := by
  refine gap_word (fun i => nativeMove (S i)) (fun i => (S i).external) ?_ w
  intro t
  obtain ⟨b,hb,hb'⟩ := A.external_uniform B ℓ hs h t
  refine ⟨b,hb,fun i g => ?_⟩
  have hh := hb' i g
  rw [Atom.disagreement_ham,Plan.Roster.ham_d,
    ← Hamming.invariant.left ((S i).native (some (.inl t)) * (S i).external g) _ 1,
    mul_inv_cancel_left,mul_one] at hh
  exact hh

include hs in
theorem uniform_guard (h : A.ExternalSplit) (j : J) (w : W (Ground r))
    (hw : A.Has (.raw (commuteWord (rename chartName w) (bitName j)))) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i g,
      gap (Framing.motion (S i) w) (site (S i) (B.e i j,g)) ≤ b i := by
  obtain ⟨b,hb,hb'⟩ := uniform_external A B ℓ hs h w
  have hg : Tendsto (fun i => gap (word (Atom.orient (nativeMove (S i))) w)
      (nativeBit (S i) (B.e i j))) l (𝓝 0) := by
    have hh := A.word_limit B ℓ hs hw
    simp only [comm_measure,rename_eval] at hh
    exact hh
  refine ⟨fun i => gap (word (Atom.orient (nativeMove (S i))) w)
    (nativeBit (S i) (B.e i j)) + 2 * b i, ?_, fun i g =>
    (site_gap (S i) (B.e i j) g w).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb' i g) (by norm_num)))⟩
  simpa using hg.add (hb.const_mul 2)

include hs in
theorem all_guards (h : A.ExternalSplit) (σ : J → Shape r)
    (hw : ∀ j t, A.Has (.raw (commuteWord (rename chartName (guardWord (σ j) t)) (bitName j)))) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧ Tendsto b l (𝓝 0) ∧
      ∀ i, Bound (S i) σ (B.e i) (b i) := by
  choose b hb hbound using fun a : J × Ground r =>
    uniform_guard A B ℓ hs h a.1 (guardWord (σ a.1) a.2) (hw a.1 a.2)
  let c : ℕ → ℝ := fun i => ∑ a, |b a i|
  have hc : Tendsto c l (𝓝 0) := by
    simpa only [abs_zero,sum_const_zero] using tendsto_finset_sum univ (fun a _ => (hb a).abs)
  refine ⟨c,fun _ => sum_nonneg (fun _ _ => abs_nonneg _),hc,?_⟩
  intro i j g t
  exact (hbound (j,t) i g).trans ((le_abs_self _).trans
    (single_le_sum (f := fun a => |b a i|) (fun _ _ => abs_nonneg _) (mem_univ (j,t))))

end

theorem concrete_guards (B : Hon.Family r k O J) (ℓ : ℕ) (σ : J → Shape r)
    (R : Relators r J (Generate.H r p J)) (C : Lift.Laws (Generate.directionMap r p J))
    {l : Filter ℕ} {M : Plan.Presentation.MatrixData ((Generate.concrete k p σ R C).pad B) p}
    {S : ∀ i, ((Generate.concrete k p σ R C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((Generate.concrete k p σ R C).presentation B ℓ).Readout M l S d) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧ Tendsto b l (𝓝 0) ∧
      ∀ i, Bound (S i) σ (B.e i) (b i) :=
  all_guards (Generate.concrete k p σ R C) B ℓ hs
    (Generate.concrete_split σ R C) σ (has_guard σ R C)

end PZK.DummyGuard
