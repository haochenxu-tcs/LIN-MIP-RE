import LinearTest.RunCircuit

/-! # Uniform external offsets and the nine-symbol coarse chart (P F.1)
Round the rational label expression exactly. In particular, the origin
probe occurs separately even when the external period is very large.
-/
namespace LinearTest.Run
open Coefficient (Near delta)
variable {L M : ℕ} [NeZero L] [NeZero M]

structure External (L M : ℕ) where
  F : ZMod L → Probe3 M
  Z : Probe3 M
  B : ZMod L → Fin 9

def offset (B : ZMod L → Fin 9) (x : ZMod L) : ℤ :=
  round (((B 0).val : ℚ) / 8 + (x.val : ℚ) / L - ((B x).val : ℚ) / 8)

def wrap (x y : ZMod L) : ℤ := if L ≤ x.val + y.val then 1 else 0

variable (D : External L M)

def mix (x : ZMod L) (t : ZMod M) : ℤ :=
  circ ((D.F x).f t) - circ ((D.F 0).f t) + offset D.B x * circ (D.Z.f t)

def shift (W : Probe3 M) (s x : ZMod L) (t : ZMod M) : Bool :=
  twist (mix D (x+s) t - mix D x t + wrap x s * circ (D.Z.f t) - circ (W.f t))

def offsetTest (d y : Probe3 M) (E : ℕ) (z : Root L M) : Bool :=
  let a := z.1.1
  let b := z.1.2
  let t := z.2.1
  let u := z.2.2
  allB [probe3 (D.F a) t u,probe3 (D.F 0) t u,probe3 D.Z t u,
    twist (mix D (a+b) t - mix D a t - mix D b t + wrap a b * circ (D.Z.f t)),
    shift D d 1 a t,shift D y (E : ZMod L) a t,angle 30 (mix D a (t+1) - mix D a t)]

def External.atBase (s : ZMod L) : External L M :=
  ⟨fun a => D.F (s+a),D.Z,fun a => D.B (s+a)⟩

noncomputable section
omit [NeZero M] [NeZero L] in
theorem offset_exact (B : ZMod L → Fin 9) (x : ZMod L) :
    offset B x = ExternalFit.labelOffset (fun y => ((B y).val : ℝ) / 8) x := by
  let f := Rat.castHom ℝ
  have hf : StrictMono f := fun _ _ h => Rat.cast_lt.mpr h
  unfold offset ExternalFit.labelOffset
  rw [← Int.map_round f hf]
  simp only [map_sub,map_add,map_div₀,map_natCast,map_ofNat]

omit [NeZero M] in
theorem offset_bound (B : ZMod L → Fin 9) (x : ZMod L) : |offset B x| ≤ 2 := by
  rw [offset_exact]
  refine ExternalFit.offset_bound (L := L) (fun y => ((B y).val : ℝ) / 8) ?_ x
  intro y
  have he : ((B y).val : ℝ) ≤ 8 := by exact_mod_cast (show (B y).val ≤ 8 by omega)
  exact ⟨by positivity,by linarith⟩

omit [NeZero M] [NeZero L] in
theorem wrap_cast (x y : ZMod L) : (wrap x y : ℝ) = Coefficient.carry x y := by
  unfold wrap Coefficient.carry
  split <;> norm_num

def T := ExternalFit.T (fun a => (D.F a).read.f) D.Z.read.f (offset D.B)

omit [NeZero M] [NeZero L] in
theorem mix_real (x : ZMod L) (t : ZMod M) : real (mix D x t) = T D x t := by
  rw [mix,real_add,real_sub,real_mul]
  rfl

omit [NeZero M] [NeZero L] in
theorem shift_ok (W : Probe3 M) (s x : ZMod L) (t : ZMod M) (h : shift D W s x t) :
    Near (50*delta) (T D (x+s) t - T D x t +
      Coefficient.carry x s * D.Z.read.f t - W.read.f t) := by
  unfold shift at h
  simpa only [real_sub,real_add,real_mul,mix_real,wrap_cast] using twist_ok h

end
end LinearTest.Run
