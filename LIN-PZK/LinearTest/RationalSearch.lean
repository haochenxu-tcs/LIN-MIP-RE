import LinearTest.Certificate
import LinearTest.FlatPR

/-!
# Effective strict value comparison for a computably supplied finite game

The bounded test runs on a primitive recursive finite table interface.
A computable function of the input may supply that table. Minimizing over
a single natural number searches all dimension pairs and all witnesses.
-/
noncomputable section
namespace LinearTest.Flat
open RationalPR Game Primrec

variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem inputs_read {w : X → Tape} (hw : Primrec w) :
    Inputs (fun x => array (read (w x))) where
  state := read_pr (hw.comp fst) (Primrec.encode.comp ((Primrec.const 0).pair snd))
  alice := read_pr (hw.comp fst) (Primrec.encode.comp ((Primrec.const 1).pair snd))
  bob := read_pr (hw.comp fst) (Primrec.encode.comp ((Primrec.const 2).pair
    ((fst.comp snd).pair (((Primrec.dom_bool Bool.toNat).comp (fst.comp (snd.comp snd))).pair
      (snd.comp (snd.comp snd))))))

theorem cert_decides {t : Y → Table} (ht : Access t) (q : ℚ) :
    Decides fun p : Y × Witness => Cert (t p.1) q p.2 := by
  exact pass_pr (ht.comp .fst) (Primrec.succ.comp (fst.comp snd))
    (Primrec.succ.comp (fst.comp (snd.comp snd)))
    (inputs_read (snd.comp (snd.comp snd))) q

/-- One test for every question-table encoding. Running time of the
preprocessing plays no role in this direction. -/
theorem strict_re_of_access {G : X → LCS} {p : X → Y} (hp : Computable p)
    {t : Y → Table} (ht : Access t) (h : ∀ x, Nonempty (Fits (G x) (t (p x)))) (q : ℚ) :
    REPred fun x => (q : ℝ) < Game.value (G x) := by
  obtain ⟨b,hb,he⟩ := cert_decides ht q
  have hb' : Computable (fun z : X × Witness => b (p z.1,z.2)) :=
    hb.to_comp.comp ((hp.comp Computable.fst).pair Computable.snd)
  refine (exists_re hb').of_eq ?_
  intro x
  obtain ⟨hf⟩ := h x
  rw [cert_iff hf]
  exact exists_congr fun w => he (p x,w)

end LinearTest.Flat
