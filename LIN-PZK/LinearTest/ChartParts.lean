import LinearTest.FiberCuts
import LinearTest.DecompResult

/-! # Subgroup components including discarded singletons in D.2(ii) -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Finset Equiv ExpanderMass Decomp
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S]
    {σ τ : S → Perm X} {h : ℝ} {K : Finset (Set X)}

def part (K : Finset (Set X)) (x : X) : Set X :=
  {y | y = x ∨ ∃ A ∈ K, x ∈ A ∧ y ∈ A}

omit [Fintype X] in
theorem part_self (K : Finset (Set X)) (x : X) : x ∈ part K x := Or.inl rfl

theorem part_good (d : Result σ h K τ) {x : X} {A : Set X} (ha : A ∈ K) (hx : x ∈ A) :
    part K x = A := by
  ext y
  refine ⟨fun hy => ?_, fun hy => Or.inr ⟨A,ha,hx,hy⟩⟩
  rcases hy with rfl|⟨B,hb,hx',hy⟩
  · exact hx
  have he : A = B := by
    by_contra hne
    exact Set.disjoint_left.mp (d.disj ha hb hne) hx hx'
  exact he.symm ▸ hy

omit [Fintype X] in
theorem part_bad {x : X} (hx : x ∈ missing K) : part K x = {x} := by
  ext y
  refine ⟨fun hy => ?_,fun h => Or.inl h⟩
  rcases hy with h|⟨A,ha,hx',_⟩
  · exact h
  · exact (hx A ha hx').elim

theorem part_stable (d : Result σ h K τ) (j : S) (x : X) :
    part K (τ j x) = part K x := by
  by_cases hx : x ∈ missing K
  · rw [d.fixed x hx j]
  simp only [missing, Set.mem_setOf_eq, not_forall, not_not] at hx
  obtain ⟨A,ha,hx⟩ := hx
  rw [part_good d ha hx, part_good d ha ((d.stable A ha j x).mp hx)]

private theorem expand_congr {p q : X → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∀ i x, p x ↔ p (τ i x)) (hq : ∀ i x, q x ↔ q (τ i x)) (he : p = q)
    (h0 : Expands (fun i => (τ i).subtypePerm (hp i)) h) :
    Expands (fun i => (τ i).subtypePerm (hq i)) h := by
  subst q
  convert h0 using 1

private theorem singleton_expand {Z : Type} [Fintype Z] [Subsingleton Z] (s : S → Perm Z)
    (hh : 0 < h) : Expands s h := by
  intro t
  have e : min (density t) (1 - density t) ≤ 0 := by
    rcases t.eq_empty_or_nonempty with ht|⟨x,hx⟩
    · exact min_le_of_left_le (by simp [ht,density,points])
    haveI : Nonempty Z := ⟨x⟩
    have ht : t = Set.univ := Set.eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    exact min_le_of_right_le (by simp [ht,density,points,Fintype.card_ne_zero])
  exact (mul_nonpos_of_nonneg_of_nonpos hh.le e).trans (sum_nonneg fun _ _ => density_nonneg _)

theorem part_expand (d : Result σ h K τ) (hh : 0 < h) (A : Set X) :
    Expands (onPart (part_stable d) A) h := by
  by_cases ha : A ∈ K
  · have he : (fun x => x ∈ A) = (fun x => part K x = A) := by
      funext x
      exact propext ⟨part_good d ha, fun he => he ▸ part_self K x⟩
    exact expand_congr (d.stable A ha) (fun j x => by rw [part_stable d]) he (d.expand A ha)
  have hsingle (x : X) (hx : part K x = A) : A = {x} := by
    rw [← hx]
    apply part_bad
    intro B hb hx'
    exact ha ((part_good d hb hx').symm.trans hx ▸ hb)
  haveI : Subsingleton {x // part K x = A} :=
    ⟨fun x y => Subtype.ext (Set.singleton_injective
      ((hsingle x x.property).symm.trans (hsingle y y.property)))⟩
  exact singleton_expand _ hh

theorem modal {L : Type} [Fintype L] [Nonempty L] [Nonempty X]
    (d : Result σ h K τ) (hh : 0 < h) (f : X → L) :
    ∃ q : Set X → L, rate (fun x => f x = q (part K x)) ≤
      (Component.cuts σ f + price σ K τ) / h := by
  obtain ⟨q,hq⟩ := partition_round (part K) τ (part_stable d) hh (part_expand d hh) f
  refine ⟨q,hq.trans (div_le_div_of_nonneg_right ?_ hh.le)⟩
  unfold Component.cuts price
  apply le_trans _ (add_le_add le_rfl (le_add_of_nonneg_left (density_nonneg _)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [rate_eq]
  apply density_union_bound
  intro x hx
  change f (τ j x) ≠ f x at hx
  exact or_iff_not_imp_right.mpr fun he => ((not_not.mp he : σ j x = τ j x).symm ▸ hx :
    f (σ j x) ≠ f x)

end LinearTest.ChartsRecovery
