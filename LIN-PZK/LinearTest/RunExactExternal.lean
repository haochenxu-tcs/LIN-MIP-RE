import LinearTest.RunExactCircuit

/-! # The same grid colors pass at every external base -/
noncomputable section
namespace LinearTest.Run
open Arithmetic Probe
open Coefficient (OnGrid Near delta)

variable {L M E : ℕ} [NeZero L] [NeZero M] (D : External L M)
    (d y : Probe3 M)

omit [NeZero L] [NeZero M] in
theorem shift_of (W : Probe3 M) (s x : ZMod L) (t : ZMod M)
    (h : Near (50*delta) (T D (x+s) t - T D x t +
      Coefficient.carry x s * D.Z.read.f t - W.read.f t)) : shift D W s x t := by
  unfold shift
  apply twist_of
  simp only [real_sub,real_add,real_mul,mix_real,wrap_cast]
  exact h

theorem external_of (w : ExternalFit.Tests L E 0 d.read.f y.read.f)
    (hf : w.F = fun x => (D.F x).read.f) (hg : w.Fu = fun x => (D.F x).read.g)
    (hh : w.Ftu = fun x => (D.F x).read.h) (hz : w.Z = D.Z.read.f)
    (hu : w.Zu = D.Z.read.g) (hv : w.Ztu = D.Z.read.h) (hc : w.c = offset D.B)
    (z : Root L M) : offsetTest D d y E z := by
  rcases z with ⟨⟨a,b⟩,t,u⟩
  have he : ExternalFit.T w.F w.Z w.c = T D := by rw [hf,hz,hc]; rfl
  have hF := w.hF
  have h0 := w.h0
  have hZ := w.hZ
  have hS := w.hsum
  have hd := w.hd
  have hy := w.hy
  have hr := w.hrange
  simp only [tripleFailure,hf,hg,hh] at hF h0
  rw [hz,hu,hv] at hZ
  rw [he] at hS hd hy hr
  simp only [ExternalFit.SumCheck,ExternalFit.ShiftCheck,ExternalFit.RangeCheck,hz] at hS hd hy hr
  simp only [offsetTest,allB,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true,and_true]
  refine ⟨probe_of _ _ _ (z3 hF a t u),probe_of _ _ _ (z2 h0 t u),probe_of _ _ _ (z2 hZ t u),
    ?_,shift_of D d 1 a t (z2 hd a t),shift_of D y E a t (z2 hy a t),?_⟩
  · apply twist_of
    simp only [real_sub,real_add,real_mul,mix_real,wrap_cast]
    exact z2 hS (a,b) t
  · apply angle_of (by norm_num)
    rw [real_sub,mix_real,mix_real,Int.cast_ofNat]
    exact z2 hr a t

omit [NeZero L] [NeZero M] in
theorem encode_coarse {B : ZMod L → ℝ}
    (h : ∀ s, ∃ k : ℤ, 0 ≤ k ∧ k ≤ 8 ∧ B s = k / (8:ℝ)) :
    ∃ b : ZMod L → Fin 9, ∀ s, ((b s).val : ℝ) / 8 = B s := by
  choose k hn hl he using h
  refine ⟨fun s => ⟨(k s).toNat,by have := hl s;omega⟩,?_⟩
  intro s
  dsimp only
  rw [he s]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (hn s)

def mono (F : ZMod M → ℝ) : Probe3 M :=
  ⟨encodeCircle ∘ F,encodeCircle ∘ F,encodeCircle ∘ F⟩

omit [NeZero M] in
theorem mono_rt {F : ZMod M → ℝ} (h : ∀ t, OnGrid (F t)) :
    (mono F).read = ⟨F,F,F⟩ :=
  probe_rt (T := ⟨F,F,F⟩) (fun t => ⟨h t,h t,h t⟩)

theorem exact_external (d y : Register M) (h : ExactExternal L E d.read y.read) :
    ∃ D : External L M, ∀ s z, offsetTest (D.atBase s) d.W y.W E z := by
  obtain ⟨F,Z,B,hF,hZ,hB,hw⟩ := h
  obtain ⟨b,hb⟩ := encode_coarse hB
  let D : External L M := ⟨fun s => mono (F s),mono Z,b⟩
  refine ⟨D,fun s z => ?_⟩
  obtain ⟨w,hf,hg,hh,hz,hu,hv,hc⟩ := hw s
  apply external_of _ _ _ w
  · funext x
    simp only [hf,D,External.atBase,mono_rt (hF _)]
  · funext x
    simp only [hg,hf,D,External.atBase,mono_rt (hF _)]
  · funext x
    simp only [hh,hf,D,External.atBase,mono_rt (hF _)]
  · simp only [hz,D,External.atBase,mono_rt hZ]
  · simp only [hu,D,External.atBase,mono_rt hZ]
  · simp only [hv,D,External.atBase,mono_rt hZ]
  · funext x
    simp only [hc,D,External.atBase,offset_exact,hb]

end LinearTest.Run
