import InputDeck
import LinearTest.TestCoverage

/-!
# Charging all external occurrences to the tested address lists

Enlarging the characteristic inserts only phase letters into the
expanded words. Counting external letters after compilation therefore
admits a bound uniform in the characteristic as well as the input.
-/

noncomputable section
namespace PZK.Input.Index.Multiply
open LinearTest LinearTest.Parity LinearTest.Test Finset
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
set_option Elab.async false

section Counts
variable {I F : Type} (s : I → Option F) (y : I) (hy : s y = none) (g : F)

private theorem underlying (p : ℕ) [Fact p.Prime] (l : List (Test.Port I)) :
    (subsets p l).map Prod.fst = (subsets 2 l).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    have hv := congrArg (List.map (v ++ ·)) ih
    simp only [List.map_map,Function.comp_def] at hv
    simp only [subsets,shift,List.map_append,List.map_map,Function.comp_def,List.nil_append]
    exact congrArg₂ (· ++ ·) ih hv

include hy in
private theorem phase_tally (n : ℕ) :
    tally s (List.replicate n (y,true)) g = 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp [List.replicate_succ,tally,hy] at ih ⊢

private theorem append_tally (a b : W I) :
    tally s (a ++ b) g = tally s a g + tally s b g := by
  simp [tally]

include hy in
private theorem poly_tally {p : ℕ} (l : List (W I × ZMod p)) :
    tally s (poly y l) g =
    ((l.map Prod.fst).map fun a => tally s a g + tally s (Test.inv a) g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change tally s (term y a ++ poly y l) _ = _
    rw [append_tally,ih,term,append_tally,append_tally,phase_tally s y hy,add_zero]
    rfl

include hy in
private theorem tally_eq (p : ℕ) [Fact p.Prime] (v : Test I) :
    tally s (compile p y v) g = tally s (compile 2 y v) g := by
  cases v with
  | raw => rfl
  | mask l => rw [compile,compile,poly_tally s y hy,poly_tally s y hy,underlying p]
  | second a b =>
    rw [compile,compile,poly_tally s y hy,poly_tally s y hy]
    rfl
end Counts

variable (w : Instance) (H : Type)

def σ : IndexedTape.Letter Key (Group w) H → Option (Group w)
  | some (.inl (.inr g)) => some g
  | _ => none

def direct (j : ListKey) (z : Bits (random w + width * 101)) : Option (Group w) :=
  some (sampledName w j.1 j.2 (((plan w).draw (coins w) z).1.2)).2

private theorem direct_law (j : ListKey) (g : Group w) :
    (𝔼 z, if direct w j z = some g then (1:ℝ) else 0) =
    frequency (addresses w j) g := by
  let f : Name w → ℝ := fun a => if a.2 = g then 1 else 0
  let q : Pos w × Digit w → ℝ := fun x => f (sampledName w j.1 j.2 x)
  refine Eq.trans (Fintype.expect_equiv ((plan w).draw (coins w)) _
    (fun p => q p.1.2) (fun z => ?_)) ?_
  · simp only [direct,Option.some.injEq,q,f]
  change (𝔼 p : (Kind16 × Pos w × Digit w) × Bits (width * 101), q p.1.2) = _
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]
  exact marginal w j.1 j.2 f

private theorem port_label (v : W (Draw.Ground 8)) (g : Group w) (j : IndexedTape.Key Key)
    (a : IndexedTape.Letter Key (Group w) H × Bool)
    (ha : a ∈ BitGame.up (BitGame.port H
      (rename Sum.inl v ++ [(Sum.inr g,true)]) j))
    (h : Group w) (hs : σ w H a.1 = some h) : g = h := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have hm (b) (hb : b ∈ BitGame.moves (IndexedTape.Key Key) H
      (rename Sum.inl v ++ [(Sum.inr g,true)]))
      (hs : σ w H (some b.1) = some h) : g = h := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp hy with hy|hy
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      contradiction
    · obtain rfl := List.mem_singleton.mp hy
      exact Option.some.inj hs
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · exact hm x hx hs
    · obtain rfl := List.mem_singleton.mp hx
      contradiction
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hm y (List.mem_reverse.mp hy) hs

private theorem chosen (b : Kind16) (x : Pos w × Digit w)
    (i : Fin ((plan w).bit.ar (b,x))) :
    ∃ j : ListKey, (sampledName w j.1 j.2 x).2 =
      ((plan w).label ((plan w).bit.name (b,x) i)).2 := by
  let a : Fin ((mixture w).ar (b,x)) :=
    ((ChartsRecovery.index ((mixture w).ar (b,x)) 101).symm i).1
  let e : (mixture w).ar (b,x) = arity b := branch_arity w b (parameter w b x)
  refine ⟨⟨b,Fin.cast e a⟩,?_⟩
  change (sampledName w b (Fin.cast e a) x).2 = ((mixture w).name (b,x) a).2
  rw [← name_eq]
  exact congrArg (fun t => ((mixture w).name (b,x) t).2) (Fin.ext rfl)

private theorem cover_at (b : Kind16 × Pos w × Digit w)
    (t : Bits ((plan w).bit.ar b)) (v)
    (hv : v ∈ reads (fun _ => true) (BitGame.emit 2 ((plan w).check (H := H) b t)))
    (a) (ha : a ∈ v) (g : Group w) (hs : σ w H a.1 = some g) :
    ∃ j : ListKey, some (sampledName w j.1 j.2 b.2).2 = some g := by
  rw [IndexedTape.Plan.check,BitGame.emit] at hv
  split at hv
  · simp only [reads,↓reduceIte,List.mem_singleton] at hv
    subst v
    contradiction
  rw [reads] at hv
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  obtain ⟨j,hj⟩ := chosen w b.1 b.2 i
  refine ⟨j,congrArg some (hj.trans ?_)⟩
  exact port_label w H (Draw.translate ((plan w).bit.off b i))
    _ ((plan w).label ((plan w).bit.name b i)).1 a ha g hs

private theorem coverage (z) (v)
    (hv : v ∈ reads (fun _ => true) (masks w H 2 z))
    (a) (ha : a ∈ v) (g : Group w) (hs : σ w H a.1 = some g) :
    ∃ j, direct w j z = some g := by
  let b := ((plan w).draw (coins w) z).1
  let t := IndexedTape.Plan.trim ((plan w).limited b).1 (((plan w).draw (coins w) z).2)
  exact cover_at w H b t v hv a ha g hs

theorem mask_occurrence :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Instance) (H : Type) (p : ℕ) [Fact p.Prime] (g : Group w),
      occurrence (σ w H) p none (masks w H p) g ≤
        C * ∑ j : ListKey, frequency (addresses w j) g := by
  refine ⟨bound 2 (width*101) (BitGame.width 2 (Draw.width IndexedTape.shifts+1)),
    Nat.cast_nonneg _,fun w H p _ g => ?_⟩
  have eq : occurrence (σ w H) p none (masks w H p) g =
      occurrence (σ w H) 2 none (masks w H 2) g := by
    apply expect_congr rfl
    intro z _
    exact tally_eq (σ w H) none rfl g p (masks w H 2 z)
  rw [eq]
  exact occurrence_bound 2 (σ w H) (direct w) (fun j => frequency (addresses w j))
    rfl (mask_width w H 2) (coverage w H) (fun j h => (direct_law w j h).le) g

end PZK.Input.Index.Multiply
