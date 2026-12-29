import Mathlib.Data.Fintype.EquivFin
import Recovery.TimeBus
import Mathlib.Computability.Primrec

/-! Primitive recursion on unbounded symbol lists. The compositional
proof makes no computability hypothesis about width-indexed functions. -/
noncomputable section
namespace LinearTest.Time.Clock
open Primrec
variable {A B S Z : Type} {m : ℕ}

def symbolCode (A : Type) [Finite A] : Primcodable A :=
  letI := Fintype.ofFinite A
  Primcodable.ofEquiv _ (Fintype.equivFin A)

theorem premap [Primcodable A] [Primcodable B] [Finite A] (u : A → B) :
    Primrec (List.map u) :=
  list_map (g:=fun _ => u) .id ((dom_fintype u).comp snd).to₂

def sweep (f : S → A → S × B) (s : S) (l : List A) : S × List B :=
  l.foldl (fun y x => ((f y.1 x).1,y.2 ++ [(f y.1 x).2])) (s,[])

theorem sweep_pr [Primcodable A] [Primcodable S] [Primcodable B]
    [Finite S] [Finite A] (f : S → A → S × B) (s : S) :
    Primrec (sweep f s) := by
  let u := fun p : (S × List B) × A => f p.1.1 p.2
  have hu : Primrec u := (dom_fintype (Function.uncurry f)).comp ((fst.comp fst).pair snd)
  exact list_foldl (h:=fun _ p => ((u p).1,p.1.2 ++ [(u p).2])) .id (const (s,[]))
    (((fst.comp hu).pair (list_concat.comp (snd.comp fst) (snd.comp hu))).comp snd).to₂

theorem sweep_ok (f : S → A → S × B) (s : S) (x : Bus A m) :
    sweep f s (List.ofFn x) = (fold (fun s a => (f s a).1) m s x,
        List.ofFn (scan f m s x)) := by
  suffices ∀ r : List B,
      (List.ofFn x).foldl (fun y x => ((f y.1 x).1,y.2 ++ [(f y.1 x).2])) (s,r) =
      (fold (fun s a => (f s a).1) m s x,r ++ List.ofFn (scan f m s x)) from by
    simpa [sweep] using this []
  induction m generalizing s with
  | zero => intros;simp [scan,fold]
  | succ n ih =>
    intro r
    rw [List.ofFn_succ,scan,List.ofFn_succ,fold,List.foldl_cons]
    simpa only [drop,Fin.cases_zero,Fin.cases_succ,List.append_assoc,List.singleton_append] using
      ih (f s (x 0)).1 (drop x) (r ++ [(f s (x 0)).2])

def combine (u : A × B → Z) (p : Option A × Option B) : Option Z :=
  match p with
  | (some a,some b) => some (u (a,b))
  | _ => none

def joinLists (u : A × B → Z) (x : List A) (y : List B) : List Z :=
  ((List.range x.length).map (fun i => combine u (x[i]?,y[i]?))).filterMap id

theorem join_pr [Primcodable A] [Primcodable B] [Primcodable Z]
    [Finite A] [Finite B] (u : A × B → Z) : Primrec₂ (joinLists u) := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  refine Primrec₂.mk (listFilterMap (g:=fun _ => id) ?_ (snd.to₂))
  refine list_map (list_range.comp (list_length.comp fst)) ?_
  exact ((dom_fintype (combine u)).comp ((list_getElem?.comp (fst.comp fst) snd).pair
    (list_getElem?.comp (snd.comp fst) snd))).to₂

theorem join_ok (u : A × B → Z) (x : Bus A m) (y : Bus B m) :
    joinLists u (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => u (x i,y i)) := by
  have h : (List.range m).map (fun i => combine u ((List.ofFn x)[i]?,(List.ofFn y)[i]?)) =
      (List.ofFn (fun i => u (x i,y i))).map some := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hj : i < m := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,
      List.getElem?_eq_getElem (show i < (List.ofFn x).length by simpa),
      List.getElem?_eq_getElem (show i < (List.ofFn y).length by simpa)]
    rfl
  rw [joinLists,List.length_ofFn,h]
  rw [List.filterMap_map]
  simp only [Function.id_comp,List.filterMap_some]

end LinearTest.Time.Clock
