import LinearTest.EffectiveTable
import LinearTest.RationalSearch

/-!
# A single search machine for all finite tables and rational thresholds

The program reads both the game table and the cut as data. Its halting
condition on any well-formed table is the strict inequality for the
finite-dimensional tensor value. It needs neither an optimal strategy nor
a modulus for the approach to the supremum.
-/

namespace LinearTest.Flat
open Primrec RationalPR

variable {X : Type} [Primcodable X]

/-- The cut may vary along with the table. -/
theorem cert_re {t : X → Table} (ht : Access t) {q : X → ℝ} (hq : RatPR q) :
    REPred fun x => ∃ w, Cert (t x) (q x) w := by
  have hd : Decides fun p : X × Witness => Cert (t p.1) (q p.1) p.2 :=
    pass_decides (ht.comp fst) (Primrec.succ.comp (fst.comp snd))
      (Primrec.succ.comp (fst.comp (snd.comp snd)))
      (inputs_read (snd.comp (snd.comp snd))) (hq.comp fst)
  obtain ⟨b, hb, he⟩ := hd
  exact (exists_re hb.to_comp).of_eq fun x => exists_congr fun w => he (x, w)

/-- Obtain a single partial-recursive program, with the standard input encoding. -/
private theorem code_of_re {p : X → Prop} (h : REPred p) :
    ∃ c : Nat.Partrec.Code, ∀ x : X, (c.eval (Encodable.encode x)).Dom ↔ p x := by
  unfold REPred Partrec at h
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨c, fun x => ?_⟩
  simp [hc]
  exact ⟨fun hs => hs.1, fun hs => ⟨hs, trivial⟩⟩

/-- The packed lists and the signed rational are both inputs to the same
program. Correctness is required only where the lists describe the game. -/
theorem universal_search :
    ∃ c : Nat.Partrec.Code, ∀ (G : Game.LCS) (p : Packed) (q : RationalPR.Code),
      Nonempty (Fits G (unpack p)) →
        ((c.eval (Encodable.encode (p, q))).Dom ↔ RationalPR.val q < Game.value G) := by
  have hr : REPred fun z : Packed × RationalPR.Code =>
      ∃ w, Cert (unpack z.1) (RationalPR.val z.2) w :=
    cert_re (unpack_access.comp fst) (RatPR.val snd)
  obtain ⟨c, hc⟩ := code_of_re hr
  refine ⟨c, fun G p q h => ?_⟩
  obtain ⟨hf⟩ := h
  exact (hc (p, q)).trans (cert_iff hf _).symm

/-- Every rational has a threshold code independent of the game. -/
theorem universal_search_rat :
    ∃ c : Nat.Partrec.Code, ∀ q : ℚ, ∃ r : RationalPR.Code, RationalPR.val r = (q : ℝ) ∧
      ∀ (G : Game.LCS) (p : Packed), Nonempty (Fits G (unpack p)) →
        ((c.eval (Encodable.encode (p, r))).Dom ↔ (q : ℝ) < Game.value G) := by
  obtain ⟨c, hc⟩ := universal_search
  refine ⟨c, fun q => ?_⟩
  obtain ⟨r, hr⟩ := val_surj q
  exact ⟨r, hr, fun G p h => by simpa only [hr] using hc G p r h⟩

end LinearTest.Flat
