import Recovery.FrAddresses

/-! Build the entire family of framed geometry witnesses simultaneously.
The rank law and the point weights agree before and after the extension. -/
noncomputable section
namespace LinearTest.Framing
open Finset Filter Equiv BitGame BitGame.ExternalPorts ChartsRecovery Draw Draw.Plan
open scoped BigOperators Classical Topology
attribute [local instance] allFrames

variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S)

/-- Transport defined on completed slot permutations at each rank. -/
abbrev Connection := ∀ j, Ground r → G.X j → MulAut (G.B j)
variable (A : Connection G)

def extend : Geometry S where
  I := G.I
  X j := G.X j × MulAut (G.B j)
  B := G.B
  mass := G.mass
  patch j := patches (G.patch j)
  perm j := lift (G.perm j) (A j)
  lab j := name (G.lab j)
  links j := links (G.patch j) (G.links j)

theorem extend_valid {δ C : ℝ} (h : G.Valid δ C) : (extend G A).Valid δ C := by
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

theorem same_repair : (extend G A).repairError = G.repairError := by
  unfold Geometry.repairError weighted
  refine sum_congr rfl fun j _ => ?_
  unfold repairMean
  dsimp only [extend]
  rw [avg_prod]
  simp only [patches,turn,repair,Fintype.expect_const]

def lawBudget (w : Law (ground r)) : ℝ := weighted G.mass fun j =>
  ExpanderMass.density {x | broken (G.perm j) (A j) w.val x}

theorem exact_laws (w : Law (ground r)) :
    (extend G A).relationError w = lawBudget G A w := by
  unfold Geometry.relationError lawBudget
  simp only [extend,relCost_lift]

def pathBudget : ℝ := weighted G.mass fun j =>
  𝔼 z, 𝔼 x, ∑ i, across (G.patch j) (G.perm j) (A j) (G.links j)
    ((chart (P.probe z)).u i).1 x

theorem exact_paths : (extend G A).pathErrorMean = pathBudget G A := by
  unfold Geometry.pathErrorMean pathBudget weighted
  refine sum_congr rfl fun j _ => ?_
  apply congrArg (fun t => G.mass j * t)
  refine expect_congr rfl fun z _ => ?_
  dsimp only [extend]
  rw [avg_prod]
  simp only [path_lift,Fintype.expect_const]

def accessBudget : ℝ := weighted G.mass fun j =>
  𝔼 z, 𝔼 x, portCost (G.perm j) (A j) (G.patch j) (G.links j) (motion S)
    (G.lab j) (atSite S) (assignment S) (P.probe z) x

theorem bound_access {δ C : ℝ} (h : G.Valid δ C) :
    (extend G A).accessError ≤ accessBudget G A := by
  unfold Geometry.accessError accessBudget weighted
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (expect_le_expect fun z _ => ?_) (h.nn j)
  exact access_bound (G.perm j) (A j) (G.patch j) (G.links j) (motion S)
    (G.lab j) (atSite S) (assignment S) (P.probe z)

theorem nn_access {δ C : ℝ} (h : G.Valid δ C) : 0 ≤ G.accessError := by
  unfold Geometry.accessError weighted
  refine sum_nonneg fun j _ => mul_nonneg (h.nn j) (expect_nonneg fun _ _ => ?_)
  refine expect_nonneg fun _ _ => ?_
  unfold ExternalPorts.transport
  positivity

def guards (V : O → Shape r) (δ : ℝ) := weighted G.mass fun j =>
  𝔼 z : P.target.Ω, ∑ i : Fin (P.target.ar z), ∑ t : Ground r,
    𝔼 x, charge (G.patch j) (G.perm j) (A j) (G.links j) (motion S)
      (G.lab j) (atSite S) δ k (P.target.name z i)
        (guardWord (V (P.target.ty (P.target.name z i))) t) x

theorem bound_guards {δ C : ℝ} (hδ : 0 < δ) (h : G.Valid δ C) (V : O → Shape r) :
    (extend G A).cutError V ≤ guards G A V δ := by
  unfold Geometry.cutError guards weighted
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.nn j)
  unfold cutMean
  refine expect_le_expect fun z _ => sum_le_sum fun i _ => ?_
  unfold Component.cuts
  refine sum_le_sum fun t _ => ?_
  exact guard_density (G.patch j) (G.perm j) (A j) (G.links j) (motion S)
    (G.lab j) (atSite S) hδ ⟨h.size j,h.rel j,h.inv j,h.dist j,h.code j⟩ k
      (P.target.name z i) (guardWord (V (P.target.ty (P.target.name z i))) t)

theorem nn_guards {δ C : ℝ} (h : G.Valid δ C) (V : O → Shape r) : 0 ≤ G.cutError V :=
  sum_nonneg fun j _ => mul_nonneg (h.nn j) (cutMean_nn ..)

end LinearTest.Framing
