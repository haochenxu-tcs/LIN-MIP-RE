import Advance.ControlGuard

/-! Signed paths in the stabilizer alphabet. Guard words are spelled
with the opposite orientation in the read convention, so positive
stabilizer generators are spelled by inverse guard words. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology
variable {r : ℕ} {G : Type} [Group G]

def guardPath (s : Shape r) : W (Ground r) → W (Controls r)
  | [] => []
  | (g,b) :: w =>
    let t := rename (Sum.inl : Ground r → Controls r) (guardWord s g)
    (if b then Test.inv t else t) ++ guardPath s w

theorem guardPath_eval (s : Shape r) (u : Controls r → G) (w : W (Ground r)) :
    word (orient u) (guardPath s w) =
      word (orient (fun g => (word (orient u) (rename Sum.inl (guardWord s g)))⁻¹)) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨x,b⟩
    cases b <;> simp only [guardPath,ite_true,Bool.false_eq_true,ite_false,
      MarkerWord.append,ih,inv_eval,word,orient,inv_inv]

def groundIncl (r : ℕ) : Chart.Block 3 r →* ChartGroup r :=
  (MonoidHom.id _).prod 1

def fixedIncl (s : Shape r) : Chart.stabilizer 3 s.v →* ChartGroup r :=
  (groundIncl r).comp (Chart.stabilizer 3 s.v).subtype

theorem guardPath_honest (s : Shape r) (w : W (Ground r)) :
    word (orient motion) (guardPath s w) = fixedIncl s (word (orient (fixedGenerators s)) w) := by
  have he (g : Ground r) : (word (orient motion)
      (rename (Sum.inl : Ground r → Controls r) (guardWord s g)))⁻¹ =
      fixedIncl s (fixedGenerators s g) := by
    rw [rename_eval]
    change (word (orient (fun x => groundIncl r (ground r x))) (guardWord s g))⁻¹ = _
    rw [word_hom,← map_inv,eval_guard]
    rfl
  simp only [guardPath_eval,he,word_hom]

theorem guards_span (s : Shape r) (x : Chart.stabilizer 3 s.v) :
    ∃ w : W (Ground r), word (orient motion) (guardPath s w) = fixedIncl s x := by
  have h : (FreeGroup.lift (fixedGenerators s)).range = ⊤ := by
    rw [← OuterKit.range_generated _ _ (FreeGroup.closure_range_of _)]
    simp only [FreeGroup.lift.of]
    exact Levi.stabilizerThree s.v s.w s.split
  have hx : x ∈ (FreeGroup.lift (fixedGenerators s)).range := h.symm ▸ Subgroup.mem_top x
  obtain ⟨v,rfl⟩ := hx
  refine ⟨OuterKit.syntaxOf v,?_⟩
  rw [guardPath_honest,OuterKit.syntax_eval]

theorem guardPath_comm (s : Shape r) (u : Controls r → G) (a : G)
    (h : ∀ g, Commute (word (orient u) (rename Sum.inl (guardWord s g))) a)
    (w : W (Ground r)) : Commute (word (orient u) (guardPath s w)) a := by
  induction w with
  | nil => exact Commute.one_left _
  | cons z w ih =>
    rcases z with ⟨x,b⟩
    rw [guardPath,MarkerWord.append]
    cases b
    · exact (h x).mul_left ih
    · simpa only [ite_true,inv_eval] using
        (show Commute ((word (orient u) (rename Sum.inl (guardWord s x)))⁻¹ *
          word (orient u) (guardPath s w)) a from (h x).inv_left.mul_left ih)

end LinearTest.Hon.Generate
