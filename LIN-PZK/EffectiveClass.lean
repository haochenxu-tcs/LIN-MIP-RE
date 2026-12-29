import Statement
import Advance.CanonGeneral

/-!
# Upper inclusion for effectively described games

The finite-dimensional semidecision argument only needs a computable
description up to renaming on the sampled support. It applies without
restrictions on arity, simulation, communication, or the running time of
the algorithm producing the description.
-/
namespace PZK
open LinearTest LinearTest.Game

/-- Both verifier representations give effective descriptions of the original
family. For the indexed case the equivalence reverses the sampler's coupling. -/
theorem Verifier.renumbered {F : Family} (V : Verifier F) : Canon.Renumbered F := by
  cases V with
  | direct u => exact u.access.renumbered
  | indexed I =>
    have he := compiled_effective I.uniform I.width I.table I.sampler I.compile
    exact ⟨fun x => (I.sampler x).game, he.access, fun x =>
      ⟨PUnit, PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
        ⟨(I.same x).symm⟩⟩⟩

/-- Games with a perfect strategy on each member and a uniform upper bound
on the entangled value of each nonmember, up to effective renumbering. -/
def EffectiveClass (s : ℝ) : Set Language :=
  {L | ∃ F : Family, Canon.Renumbered F ∧
    (∀ x, L x → attained (F x)) ∧ (∀ x, ¬ L x → value (F x) ≤ s)}

theorem pzkLog_subset_effective (s : ℝ) : PZKLog s ⊆ EffectiveClass s := by
  rintro L ⟨F,V,h,S,_,⟨hy,hn⟩,_⟩
  refine ⟨F,V.renumbered,fun x hx => ?_,hn⟩
  obtain ⟨T,hT,_⟩ := hy x hx
  exact ⟨T,hT⟩

theorem effective_upper {s : ℝ} (hs : s < 1) : EffectiveClass s ⊆ RE := by
  rintro L ⟨F,hF,hy,hn⟩
  exact hF.upper hs hy hn

/-- Conditional model independence. A single threshold from Theorem 10.1
works simultaneously for every intermediate language class. -/
theorem Theorem10_1.intermediate (h : Theorem10_1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ PZKLog s = RE ∧ (∀ L ∈ RE, Precise s L) ∧
      ∀ C : Set Language, {L | Precise s L} ⊆ C → C ⊆ EffectiveClass s → C = RE := by
  obtain ⟨s,hp,hs,he,hprec⟩ := h
  exact ⟨s,hp,hs,he,hprec,fun _ hlo hhi =>
    Set.Subset.antisymm (hhi.trans (effective_upper hs)) (fun L hL => hlo (hprec L hL))⟩

end PZK
