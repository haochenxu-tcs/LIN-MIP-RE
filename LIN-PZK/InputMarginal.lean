import InputMixture

/-!
# Actual address lists for every port of every arithmetic branch

One fixed key and an ordered list of L⁸ group addresses with repetitions
give the complete marginal law. The result applies after the four-bit
branch selection, with the original joint parameter distribution inside
that branch. This includes the nine nonuniform symbol laws.
-/

noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.ChartsRecovery LinearTest.Table8 Finset
open scoped BigOperators Classical
set_option maxHeartbeats 300000
set_option Elab.async false
set_option synthInstance.maxSize 8192

variable (w : Instance)

def arity : Kind16 → ℕ
  | none => template.queryCount
  | some _ => 4

theorem branch_arity (i : Kind16) (x : (branch w i).Ω) :
    (branch w i).ar x = arity i := by
  rcases i with _|(_|(_|_)) <;> rfl

def queryName (i : Kind16) (a : Fin (arity i)) (x : (branch w i).Ω) : Name w :=
  branchName w i ((branch w i).name x (Fin.cast (branch_arity w i x).symm a))

def sampledName (i : Kind16) (a : Fin (arity i)) (p : Pos w × Digit w) : Name w :=
  queryName w i a (parameter w i p)

theorem name_eq (i : Kind16) (a : Fin (arity i)) (p : Pos w × Digit w) :
    (mixture w).name (i,p) (Fin.cast (branch_arity w i (parameter w i p)).symm a) = sampledName w i a p := rfl

theorem branch_marginal (i : Kind16) (a : Fin (arity i)) (index : Name w → Pos w) :
    AddressDigits.HasList (fun x => index (queryName w i a x)) := by
  rcases i with _|(_|(_|b))
  · exact ⟨fun j => index (queryName w none a j),fun _ => rfl⟩
  · exact CarryQueries.inc_marginal (ty w) (dig w) (constant w 0) (constant w 2) index a
  · exact CarryQueries.add_marginal (ty w) (dig w) (constant w 2)
      (id : Digit w → Digit w) CarryQueries.listed_uniform index a
  · exact CarryQueries.add_marginal (ty w) (dig w) (constant w 2)
      (fun j : Pos w => letter w.E j (out b)) (CarryQueries.listed_symbol _) index a

theorem sampled_marginal (i : Kind16) (a : Fin (arity i)) (index : Name w → Pos w) :
    AddressDigits.HasList (fun p => index (sampledName w i a p)) := by
  obtain ⟨v,hv⟩ := branch_marginal w i a index
  refine ⟨v,fun f => ?_⟩
  exact (parameter_law w i (fun x => f (index (queryName w i a x)))).trans (hv f)

private theorem signal_in_range (s : Signal w) : ∃ j, place w j = (signal w s).2 := by
  rcases s with i|d
  · exact ⟨0,AddressGroup.φ_zero _⟩
  · exact ⟨AddressDigits.address d,rfl⟩

private theorem address_in_range (j : Pos w) (t : template.Token) :
    ∃ k, place w k = (address w j t).2 := by
  rw [address]
  split
  · exact signal_in_range w _
  · exact ⟨j,rfl⟩

private theorem signal_key (u : Port) (j k : Pos w) :
    (signal w (port w j u)).1 = (signal w (port w k u)).1 := by
  cases u with
  | none => rfl
  | some i =>
    simp only [port]
    split_ifs <;> rfl

private theorem address_key (t : template.Token) (j k : Pos w) :
    (address w j t).1 = (address w k t).1 := by
  by_cases h : ∃ u, tag u = t
  · obtain ⟨u,rfl⟩ := h
    rw [address_tag,address_tag]
    exact signal_key w _ _ _
  · simp [address,h]

theorem query_in_range (i : Kind16) (a : Fin (arity i)) (x : (branch w i).Ω) :
    ∃ j, place w j = (queryName w i a x).2 := by
  have hc (u : Fin 3) : ∃ j, place w j = (constant w u).2 := signal_in_range w (.inl u)
  have hd (t : Digit w) : ∃ j, place w j = (dig w t).2 := signal_in_range w (.inr t)
  rcases i with _|(_|(_|b))
  · exact address_in_range w x (template.queryIndex.symm a).1
  · change Fin 4 at a
    change Digit w at x
    fin_cases a
    · exact hd x
    · exact hc 0
    · exact hd (x+1)
    · exact hc 2
  · change Fin 4 at a
    change Digit w × Digit w at x
    fin_cases a
    · exact hd x.2
    · exact hd x.1
    · exact hd (x.2+x.1)
    · exact hc 2
  · change Fin 4 at a
    change Pos w × Digit w at x
    fin_cases a
    · exact hd x.2
    · exact hd (letter w.E x.1 (out b))
    · exact hd (x.2+letter w.E x.1 (out b))
    · exact hc 2

private theorem sameFour {Y Z : Type} (p : Y → Z) (x y : Fin 4 → Y)
    (h0 : p (x 0) = p (y 0)) (h1 : p (x 1) = p (y 1))
    (h2 : p (x 2) = p (y 2)) (h3 : p (x 3) = p (y 3))
    (a : Fin 4) : p (x a) = p (y a) := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem inc_key (x y : Digit w) (a : Fin 4) :
    ((CarryQueries.incOp (dig w) (constant w 0) (constant w 2) x) a).1 =
      ((CarryQueries.incOp (dig w) (constant w 0) (constant w 2) y) a).1 := by
  exact sameFour Prod.fst (CarryQueries.incOp (dig w) (constant w 0) (constant w 2) x)
    (CarryQueries.incOp (dig w) (constant w 0) (constant w 2) y)
    (Eq.refl (Sum.inl 3)) (Eq.refl (constant w 0).1)
    (Eq.refl (Sum.inl 3)) (Eq.refl (constant w 2).1) a

private theorem sum_key (x y u v : Digit w) (a : Fin 4) :
    ((CarryQueries.addOp (dig w) (constant w 2) id (x,u)) a).1 =
      ((CarryQueries.addOp (dig w) (constant w 2) id (y,v)) a).1 := by
  exact sameFour Prod.fst (CarryQueries.addOp (dig w) (constant w 2) id (x,u))
    (CarryQueries.addOp (dig w) (constant w 2) id (y,v))
    (Eq.refl (Sum.inl 3)) (Eq.refl (Sum.inl 3))
    (Eq.refl (Sum.inl 3)) (Eq.refl (constant w 2).1) a

theorem query_key (i : Kind16) (a : Fin (arity i)) (x y : (branch w i).Ω) :
    (queryName w i a x).1 = (queryName w i a y).1 := by
  rcases i with _|(_|(_|b))
  · exact address_key w (template.queryIndex.symm a).1 x y
  · exact inc_key w x y a
  · change Digit w × Digit w at x y
    exact sum_key w x.1 y.1 x.2 y.2 a
  · change Pos w × Digit w at x y
    exact sum_key w (letter w.E x.1 (out b)) (letter w.E y.1 (out b)) x.2 y.2 a

theorem mixture_marginal (i : Kind16) (a : Fin (arity i)) :
    ∃ (k : Key) (v : Pos w → Pos w), ∀ f : Name w → ℝ,
      (𝔼 p, f (sampledName w i a p)) = 𝔼 j, f (k,place w (v j)) := by
  let index (u : Name w) := Function.invFun (place w) u.2
  let k := (sampledName w i a (0,0)).1
  obtain ⟨v,hv⟩ := sampled_marginal w i a index
  refine ⟨k,v,fun f => ?_⟩
  refine Eq.trans ?_ (hv (fun j => f (k,place w j)))
  apply expect_congr rfl
  intro p _
  apply congrArg f
  exact Prod.ext (query_key w i a (parameter w i p) (parameter w i (0,0)))
    (Function.invFun_eq (query_in_range w i a (parameter w i p))).symm

end PZK.Input.Index
