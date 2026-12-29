import Recovery.TimePlan
import Recovery.TimeTokens
import Recovery.TimeFull
import LinearTest.DrawPadded

/-! # The arithmetic branch of the padded plan on its original bit tape

The same finite program works at every width. Neither the ports nor
the finite table entries depend on E. In particular this is the mask
of the parity verifier, including the omitted zero offsets and both
occurrences of every nonzero offset.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace LinearTest.Time
open Table8 Parity Finset

variable {k m : ℕ} (H : PolyGate.Poly k)

def ports (i : Fin (arity H)) : Probe.PortData (Draw.Ground 8) (Tokens H) :=
  let q := (position (Token H) Move).symm i
  (Draw.translate (Table8.move q.1.2.2),(q.1.1,q.2),q.1.2.1)

theorem ports_width (i : Fin (arity H)) : (ports H i).1.length ≤ templateWidth :=
  Draw.width_le (univ.image Table8.move) _ (mem_image_of_mem _ (mem_univ _))

variable {L : ℕ} (hl : templateWidth ≤ L)

def masks (U : Type) [Fintype U] :=
  Probe.mask U (ports H) (fun i => (ports_width H i).trans hl) (codeLane H) (firstLane H) (secondLane H)
    (.table Prod.fst) (checker H)

private theorem offset_degree {A : Type} [Finite A] (p : Program A Bool)
    (h : p.degree = 1) : p.offsetCode.degree = 1 := by
  simp [Program.offsetCode,Program.present,Program.degree,Program.cyclic,
    Program.elementary,Program.bundle,Program.triple,Program.plus,Program.unitWord,
    Program.zeros,h]

private theorem palette_degree {A : Type} [Finite A] (e a b : A → Bool) :
    (Probe.palette (.table e) (.table a) (.table b)).degree = 1 := by
  have hs (j : Fin 5) : (Program.site (.table e) (.table a) (.table b) j).offsetCode.degree = 1 :=
    offset_degree _ (by fin_cases j <;> rfl)
  simp only [Probe.palette,Program.five,Program.degree,hs,max_self]

theorem masks_degree (U : Type) [Fintype U] : (masks H hl U).degree = 1 := by
  have hp : (Probe.palette (codeLane H) (firstLane H) (secondLane H)).degree = 1 :=
    palette_degree _ _ _
  simp only [masks,Probe.mask,Program.degree,checker_degree,hp,max_self]

theorem masks_cost (U : Type) [Fintype U] (n : ℕ) :
    (masks H hl U).time n ≤ (masks H hl U).coeff * (n+1) := by
  simpa only [masks_degree,pow_one] using (masks H hl U).polynomial n

theorem masks_output (U : Type) [Fintype U] (t : ℕ) (hm : 0 < m) (e : Digits m) (E : Draw.Residue m) (he : num e = E)
    (v : Draw.Parameters m (0+t)) (w : Bits (arity H)) (i : Fin m) :
    let P := Table8.plan H hm E
    let Q := Draw.padded t U P
    let x := load H e (Draw.discard t P v) w
    Encode.unbox (Program.contents ((masks H hl U).execute m x).1 i) =
      Encode.translate (Probe.lamp _ i.val) (Draw.run U (Q.probe v).native w) := by
  subst E
  let P := Table8.plan H hm (num e)
  let Q := Draw.padded t U P
  let x := load H e (Draw.discard t P v) w
  simp only [Program.execute_spec,Program.buffer_eq]
  exact Probe.plan_mask Q v (L:=L) (fun i => (ports_width H i).trans hl) (codeLane H) (firstLane H)
    (secondLane H) (.table Prod.fst) (checker H) x i rfl (num_address v.1)
    (num_address v.2.1) (checker_ok H hm e _ w i)

end LinearTest.Time
