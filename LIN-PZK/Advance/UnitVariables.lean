import Advance.UnitRatios

/-! The actual input wires, read as natural numbers, solve the original
polynomial. In particular the witness below is a specific tuple of entries
of the integer assignment, not just an existence statement. -/
noncomputable section
namespace LinearTest.Arithmetic.Decoder
open PolyGate
set_option maxHeartbeats 240000

variable {E k : ℕ} {H : Poly k}

def numbers (H : Poly k) (z : Wire H → ℤ) (i : Fin k) : ℕ :=
  (z (loc H (.var i))).toNat

private theorem emitted {α : Type} (w : Poly k → α) (x : α → ℚ)
    (hx : x (w .zero) = 0) (he : x (w .code) = E)
    (hm : x (w .endpoint) = 0) (y : Fin k → ℕ) (hy : ∀ i, x (w (.var i)) = y i)
    (p : Poly k) (hs : Registers.Solves (emit w p) x) :
    x (w p) = (eval p E 0 y : ℚ) := by
  have cons (g : Registers.Gate α) (L : List (Registers.Gate α)) :
      Registers.Solves (g :: L) x ↔ Registers.Holds x g ∧ Registers.Solves L x := by
    simp [Registers.Solves]
  have append (L R : List (Registers.Gate α)) :
      Registers.Solves (L ++ R) x ↔ Registers.Solves L x ∧ Registers.Solves R x := by
    simp [Registers.Solves,or_imp,forall_and]
  induction p with
  | add p q hp hq | mul p q hp hq =>
    rw [emit,cons,append] at hs
    obtain ⟨h,hp',hq'⟩ := hs
    simp only [Registers.Holds,hp hp',hq hq'] at h
    simpa only [eval,Int.cast_add,Int.cast_mul] using h.symm
  | neg p hp =>
    rw [emit,cons] at hs
    obtain ⟨h,hp'⟩ := hs
    simp only [Registers.Holds,hp hp',hx] at h
    rw [eval,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right h
  | one => simpa [emit,Registers.Solves,Registers.Holds,eval] using hs
  | _ => simp [eval,he,hm,hy,hx]

theorem integer_witness (H : Poly k) (z : Wire H → ℤ)
    (hs : Registers.Solves (zeroGates H) (fun j => (z j : ℚ)))
    (hc : z (code H) = E) :
    z (endpoint H) = 0 ∧ (∀ i, z (loc H (.var i)) = (numbers H z i : ℤ)) ∧
    eval H E 0 (numbers H z) = 0 := by
  let x := fun j => (z j : ℚ)
  have h0 : x (loc H .zero) = 0 := hs (.zero (loc H .zero)) (by simp [zeroGates,gates])
  have hm : x (endpoint H) = 0 := hs (.zero (endpoint H)) (by simp [zeroGates])
  have hH : x (loc H H) = 0 := hs (.zero (loc H H)) (by simp [zeroGates,gates])
  have he : x (loc H .code) = E := by
    rw [show loc H .code = code H by simp [loc,support,code]]
    simp [x,hc]
  have hg : Registers.Solves (gates H) x := fun g h => hs g (List.mem_cons_of_mem _ h)
  have ha (i : Fin k) : z (loc H (.var i)) = (numbers H z i : ℤ) := by
    obtain ⟨n,hn⟩ := inputs_nat hg (fun j => ⟨z j,rfl⟩) (some i)
    change (z (loc H (.var i)) : ℚ) = n at hn
    have hn' : z (loc H (.var i)) = (n : ℤ) := by exact_mod_cast hn
    exact (Int.toNat_of_nonneg (hn' ▸ Int.natCast_nonneg n)).symm
  have hv (i : Fin k) : x (loc H (.var i)) = numbers H z i := by
    unfold x
    exact_mod_cast ha i
  have hr : Registers.Solves (emit (loc H) H) x :=
    fun g h => hg g (by simp [gates,h])
  have hp := emitted (loc H) x h0 he hm _ hv H hr
  rw [hH] at hp
  refine ⟨?_,ha,?_⟩
  · unfold x at hm
    exact_mod_cast hm
  · exact_mod_cast hp.symm

end LinearTest.Arithmetic.Decoder
