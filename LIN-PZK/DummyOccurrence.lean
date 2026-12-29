import DummyFixed
import InputOccurrences
import LinearTest.DrawMix

/-!
# The internal alphabet and external occurrence weights

Every retained fixed test uses only the embedded internal alphabet,
even after polynomial expansion. All external occurrences therefore
come from the arithmetic masks. Their weights count the repetitions
in the actual joint sample.
-/

noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Test LinearTest.Parity LinearTest.Correction
  Multiply Finset
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

variable (w : Instance) {H : Type}

theorem internal (j : IndexedTape.Letter Key (Group w) H) (h : σ w H j = none) :
    ∃ a, incl w a = j := by
  rcases j with _ | ((x | g) | a)
  · exact ⟨none,rfl⟩
  · exact ⟨some (.inl x),rfl⟩
  · contradiction
  · exact ⟨some (.inr a),rfl⟩

theorem external (j : IndexedTape.Letter Key (Group w) H) (g : Group w)
    (h : σ w H j = some g) : IndexedTape.ext Key H g = j := by
  rcases j with _ | ((x | y) | a) <;> try contradiction
  exact congrArg (IndexedTape.ext Key H) (Option.some.inj h).symm

theorem sigma_incl (a : BitGame.Name (Draw.Ground 8) J H) :
    σ w H (incl w a) = none := by
  rcases a with _ | (_ | _) <;> rfl

theorem sigma_ext (g : Group w) : σ w H (IndexedTape.ext Key H g) = some g := rfl

private theorem send_internal (t : Test (BitGame.Name (Draw.Ground 8) J H))
    (v) (hv : v ∈ reads (fun _ => true) (Hon.send (incl w) t)) (a) (ha : a ∈ v) :
    σ w H a.1 = none := by
  have hm (u : W (BitGame.Name (Draw.Ground 8) J H)) (ha : a ∈ rename (incl w) u) :
      σ w H a.1 = none := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact sigma_incl w _
  cases t with
  | raw u =>
    simp only [Hon.send,reads,↓reduceIte,List.mem_singleton] at hv
    exact hm u (hv ▸ ha)
  | mask l =>
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
    exact hm u.1 ha
  | second u v' =>
    simp only [Hon.send,reads,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact hm u ha
    · exact hm v' ha

private theorem tally_vanish {I F : Type} (s : I → Option F) (g : F) (v : W I)
    (h : ∀ a ∈ v, s a.1 = none) : tally s v g = 0 := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    have hx := h x List.mem_cons_self
    specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simpa only [tally,List.map_cons,List.sum_cons,hx,reduceCtorEq,↓reduceIte,zero_add] using ih

variable [Fintype H] (A : Hon.System 8 0 J H)

theorem fixed_zero (p : ℕ) [Fact p.Prime] (g : Group w) :
    occurrence (σ w (Hon.Aux 8 J H)) p none (tests A w) g = 0 := by
  unfold occurrence
  refine expect_eq_zero fun z _ => ?_
  apply tally_vanish
  exact compile_all p (fun j => σ w (Hon.Aux 8 J H) j = none) rfl _
    (send_internal w (fixedTape A z))

theorem occurrence_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Instance) (p : ℕ) [Fact p.Prime] (g : Group w),
      occurrence (σ w (Hon.Aux 8 J H)) p none
        (Draw.mix (tests A w) (masks w (Hon.Aux 8 J H) p)) g ≤
      C * ((∑ s : Generator, pointLaw (gen w s) g) +
        ∑ j : ListKey, frequency (addresses w j) g) := by
  obtain ⟨C,hC,h⟩ := mask_occurrence
  refine ⟨C/2,by positivity,fun w p _ g => ?_⟩
  have eq := Draw.mix_eval (tests A w) (masks w (Hon.Aux 8 J H) p)
    (fun t => tally (σ w (Hon.Aux 8 J H)) (compile p none t) g)
  refine eq.le.trans ?_
  change (occurrence _ p none (tests A w) g + occurrence _ p none (masks w _ p) g) / 2 ≤ _
  rw [fixed_zero,zero_add,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((h w _ p g).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => pointLaw_nonneg _ _)) hC)) (by norm_num)

end PZK.Input.Index.Dummy
