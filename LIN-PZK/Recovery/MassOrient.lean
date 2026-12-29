import Recovery.MassMask

/-!
# Using one gluing in both directions

Start with separately chosen intertwiners for the directed matches.
Use one representative on each pair and its inverse on the opposite
slot. This preserves both the near-identity bound and equivariance.
-/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open ExpanderMass Filter
open scoped Classical Topology

theorem exchange_inv : ∀ t, exchange (exchange t) = t := by decide
theorem exchange_ne : ∀ t, (exchange t).1 ≠ t.1 := by decide

variable {X L : Type}

def orient (g : Tag → Equiv.Perm X) (t : Tag) : Equiv.Perm X :=
  if t.1 < (exchange t).1 then g t else (g (exchange t)).symm

theorem orient_back (g : Tag → Equiv.Perm X) (t : Tag) (x : X) :
    orient g (exchange t) (orient g t x) = x := by
  rcases lt_or_gt_of_ne (exchange_ne t) with h | h
  · simp [orient,h,not_lt_of_ge h.le,exchange_inv]
  · simp [orient,h,not_lt_of_ge h.le,exchange_inv]

theorem orient_commute [Group L] [MulAction L X] (g : Tag → Equiv.Perm X)
    (hg : ∀ t (a : L) x, g t (a • x) = a • g t x) (a : L) (t : Tag) (x : X) :
    orient g t (a • x) = a • orient g t x := by
  unfold orient
  split
  · exact hg t a x
  · rw [Equiv.symm_apply_eq,hg,Equiv.apply_symm_apply]

variable {kind : Tag → Fin 3} {D : Fin 3 → Type}

private theorem cast_step (M : ∀ t, D (kind t) → X → X)
    {s t : Tag} (h : s = t) (e : D (kind t) = D (kind s)) (d : D (kind t)) (x : X) :
    M s (cast e d) x = M t d x := by
  subst s
  rfl

theorem orient_match (M : ∀ t, D (kind t) → X → X)
    (hk : ∀ t, kind t = kind (exchange t)) (g : Tag → Equiv.Perm X)
    (hg : ∀ t d x, g t (M t d x) = M (exchange t) (cast (congrArg D (hk t)) d) (g t x))
    (t : Tag) (d : D (kind t)) (x : X) :
    orient g t (M t d x) = M (exchange t) (cast (congrArg D (hk t)) d) (orient g t x) := by
  unfold orient
  split
  · exact hg _ _ _
  · rw [Equiv.symm_apply_eq,hg,Equiv.apply_symm_apply,cast_cast]
    exact (cast_step M (exchange_inv t) _ d x).symm

theorem orient_close {Y : ℕ → Type} [∀ n, Fintype (Y n)]
    (g : ∀ n, Tag → Equiv.Perm (Y n))
    (h : ∀ t, Tendsto (fun n => density {x | g n t x ≠ x}) atTop (𝓝 0)) (t : Tag) :
    Tendsto (fun n => density {x | orient (g n) t x ≠ x}) atTop (𝓝 0) := by
  by_cases he : t.1 < (exchange t).1
  · simpa only [orient,if_pos he] using h t
  · apply (h (exchange t)).congr'
    filter_upwards with n
    congr 1
    ext x
    simp only [Set.mem_setOf_eq,orient,if_neg he]
    exact (not_congr (((g n (exchange t)).symm_apply_eq).trans eq_comm)).symm

end LinearTest.PanelRepair.Atlas
