import IndexedDirect
import Advance.PathDirectAccess
import Advance.PathDirectPaths
import Advance.PathDirectCuts

/-!
# Framed indexed geometry

Average each rank over all changes of frame. The number of occurrences
may vary with the query. Uniform bounds per address and shifted port
are summed under the actual joint law.
-/
noncomputable section
namespace PZK.IndexedTape.Plan.Geometry
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8 Filter
  LinearTest.BitGame LinearTest.BitGame.ExternalPorts LinearTest.Draw Finset
  LinearTest.Framing LinearTest.ExpanderMass
open scoped Topology Classical BigOperators
attribute [local instance] allFrames
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
variable {K F H : Type} {p n : ℕ} [Fact p.Prime] {P : Plan K F n} {S : P.Points H p}
    (G : Geometry S) {δ C : ℝ}

abbrev Connection := ∀ j, Ground 8 → G.X j → MulAut (G.B j)
variable (A : G.Connection)

def extend : Geometry S where
  I := G.I
  X j := G.X j × MulAut (G.B j)
  B := G.B
  mass := G.mass
  patch j := patches (G.patch j)
  perm j := lift (G.perm j) (A j)
  lab j := name (G.lab j)
  links j := Framing.links (G.patch j) (G.links j)

theorem extend_valid (h : G.Valid δ C) : (G.extend A).Valid δ C := by
  refine ⟨h.nn,h.prob,h.exp2,?_,fun j z => h.size j z.1,fun j z => h.rel j z.1,
    fun j z => turn_inv (G.patch j z.1) z.2 (h.inv j z.1),
    fun j z => h.dist j z.1,fun j z => h.code j z.1,fun j z => h.signal j z.1⟩
  intro x
  refine le_trans (sum_le_sum fun j _ => ?_) (h.cov x)
  apply le_of_eq
  congr 1
  dsimp only [extend]
  rw [avg_prod]
  refine expect_congr rfl fun y _ => ?_
  exact Fintype.expect_const (ι := MulAut (G.B j)) (𝔼 t, if (G.patch j y).link t = x then (1:ℝ) else 0)

theorem same_repair : (G.extend A).repairError = G.repairError := by
  unfold repairError weighted
  refine sum_congr rfl fun j _ => ?_
  unfold repairMean
  dsimp only [extend]
  rw [avg_prod]
  simp only [patches,turn,repair,Fintype.expect_const]

theorem exact_laws (w : Law (ground 8)) :
    (G.extend A).relationError w =
      ∑ j, G.mass j * density {x | broken (G.perm j) (A j) w.val x} := by
  simp only [relationError,weighted,extend,relCost_lift]

def profile (w : Test.W (Ground 8)) : ℝ :=
  ∑ j, G.mass j * density {x | ¬ sameProfile (n*101) (G.patch j) (G.perm j) (A j) w x}

theorem profile_nn (h : G.Valid δ C) (w : Test.W (Ground 8)) : 0 ≤ G.profile A w :=
  sum_nonneg fun j _ => mul_nonneg (h.nn j) (density_nonneg _)

theorem profile_bounds (h : G.Valid δ C) :
    0 ≤ (G.extend A).profileErrorMean ∧
      (G.extend A).profileErrorMean ≤ ∑ z ∈ shifts, G.profile A (translate z) := by
  constructor
  · refine sum_nonneg fun j _ => mul_nonneg (h.nn j)
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_)
    unfold mismatch
    split <;> norm_num
  unfold profileErrorMean weighted profile
  rw [sum_comm (s:=shifts)]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h.nn j)
  apply expect_le univ_nonempty
  intro z _
  change discrepancy (n*101) (patches (G.patch j)) (lift (G.perm j) (A j)) (chart (P.access z)) ≤ _
  rw [discrepancy_exact]
  exact mismatch_density _ _ _ _ _ _ _
    (fun i => ⟨P.bit.off z i,(P.limited z).2 i,rfl⟩)

private theorem aggregate {I Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]
    (m : I → ℝ) (k : Ω → ℕ) (f : I → Ω → ℝ) (g : I → ∀ z, Fin (k z) → ℝ)
    {q : ℕ} {e : ℝ} (hm : ∀ i, 0 ≤ m i) (hk : ∀ z, k z ≤ q) (he : 0 ≤ e)
    (hf : ∀ i z, f i z ≤ ∑ a, g i z a) (hg : ∀ z a, ∑ i, m i * g i z a ≤ e) :
    (∑ i, m i * (𝔼 z, f i z)) ≤ q * e := by
  simp only [mul_expect,← expect_sum_comm]
  refine expect_le univ_nonempty fun z _ => ?_
  calc
    _ ≤ ∑ i, m i * ∑ a, g i z a :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i z) (hm i)
    _ = ∑ a, ∑ i, m i * g i z a := by simp only [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _a : Fin (k z), e := sum_le_sum fun a _ => hg z a
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk z)) he

def position (z : P.source.Ω) (i : Fin (P.bit.ar z)) : ℝ :=
  ∑ j, G.mass j * (𝔼 x,
    (occurrence (G.patch j) (G.perm j) (A j) (G.lab j)
      S.point (P.access z) x i : ℝ) / (G.patch j x).size)

theorem access_bounds (h : G.Valid δ C) {e : ℝ} (he : 0 ≤ e)
    (hp : ∀ z i, G.position A z i ≤ e) :
    0 ≤ (G.extend A).accessError ∧ (G.extend A).accessError ≤ ((n*101:ℕ) : ℝ)*e := by
  constructor
  · refine sum_nonneg fun j _ => mul_nonneg (h.nn j)
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_)
    unfold ExternalPorts.transport
    positivity
  letI : Nonempty P.bit.Ω := P.pop
  refine aggregate G.mass P.bit.ar
    (fun j z => displacement ((G.extend A).patch j) ((G.extend A).perm j)
      ((G.extend A).lab j) S.point (P.access z))
    (fun j z i => 𝔼 x, (occurrence (G.patch j) (G.perm j) (A j) (G.lab j)
      S.point (P.access z) x i : ℝ) / (G.patch j x).size)
    h.nn (fun z => (P.limited z).1) he ?_ hp
  intro j z
  dsimp only [extend]
  rw [displacement_exact,← expect_sum_comm]
  exact expect_le_expect fun x _ => directPort_le .. 

def guard (b : P.target.J) (t : Ground 8) : ℝ :=
  ∑ j, G.mass j * (𝔼 x, guardMiss (G.perm j) (A j) (G.lab j) b
    (guardWord (layout (P.target.ty b)) t) x)

def profiles : ℝ := ∑ t : Ground 8, ∑ o : Style, G.profile A (guardWord (layout o) t)

theorem cut_bounds (h : G.Valid δ C) {e : ℝ} (he : 0 ≤ e)
    (hg : ∀ b t, G.guard A b t ≤ e) :
    0 ≤ (G.extend A).cutError ∧ (G.extend A).cutError ≤
      ((n*101:ℕ) : ℝ)*(G.profiles A + Fintype.card (Ground 8)*e) := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (h.nn j) (cutMean_nn ..)
  letI : Nonempty P.target.Ω := P.pop
  let u (b : P.target.J) (t : Ground 8) := guardWord (layout (P.target.ty b)) t
  let cost (j : G.I) (b : P.target.J) (t : Ground 8) :=
    𝔼 x, directGuard (n*101) (G.patch j) (G.perm j) (A j) (G.lab j) b (u b t) x
  have hn : 0 ≤ G.profiles A := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => G.profile_nn A h _
  refine aggregate G.mass P.target.ar
    (fun j z => ∑ i, Component.cuts
      (ChartsRecovery.read ((G.extend A).perm j) ∘ guardWord (layout (P.target.ty (P.target.name z i))))
      ((G.extend A).bits j (P.target.name z i)))
    (fun j z i => ∑ t, cost j (P.target.name z i) t)
    h.nn (fun z => (P.target_limited z).1) (add_nonneg hn (mul_nonneg (Nat.cast_nonneg _) he)) ?_ ?_
  · intro j z
    exact sum_le_sum fun i _ => sum_le_sum fun t _ =>
      directGuard_density (n*101) (G.patch j) (G.perm j) (A j) (G.lab j)
        (P.target.name z i) (u (P.target.name z i) t)
  · intro z i
    let b := P.target.name z i
    simp only [mul_sum]
    rw [sum_comm,profiles,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have hh : G.profile A (u b t) ≤ ∑ o : Style, G.profile A (guardWord (layout o) t) :=
      single_le_sum (f := fun o => G.profile A (guardWord (layout o) t))
        (fun _ _ => G.profile_nn A h _) (mem_univ (P.target.ty b))
    refine le_trans ?_ (add_le_add hh (hg b t))
    unfold profile guard
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (directGuard_mean (n*101) (G.patch j) (G.perm j)
      (A j) (G.lab j) b (u b t)) (h.nn j)

end PZK.IndexedTape.Plan.Geometry
