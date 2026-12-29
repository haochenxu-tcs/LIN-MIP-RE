import LinearTest.RunExact

/-! # Encoding the exact grid witnesses as finite alphabets -/
noncomputable section
namespace LinearTest.Run
open HonestGate (SignedGrid TripleGrid WireGrid Grid)
open Coefficient (OnGrid)
open Valuation (Charts)
open scoped Classical

def encodeCircle (x : ℝ) : CircleBin :=
  if h : OnGrid x then
    ⟨h.choose.toNat,by
      obtain ⟨hn,hl,_⟩ := h.choose_spec
      have hm : Coefficient.mesh = 1125899906842624 := by norm_num [Coefficient.mesh]
      omega⟩
  else 0

def encodeLift (x : ℝ) : LiftBin :=
  if h : SignedGrid x then
    ⟨(h.choose + 562949953421312).toNat,by
      obtain ⟨hl,_⟩ := h.choose_spec
      have hm : Coefficient.mesh = 1125899906842624 := by norm_num [Coefficient.mesh]
      rw [abs_le] at hl
      omega⟩
  else 0

theorem circle_rt {x : ℝ} (h : OnGrid x) : real (circ (encodeCircle x)) = x := by
  obtain ⟨hn,_,he⟩ := h.choose_spec
  rw [encodeCircle,dif_pos h,circ]
  dsimp only
  rw [Int.toNat_of_nonneg hn]
  exact he.symm

theorem lift_rt {x : ℝ} (h : SignedGrid x) : real (lift (encodeLift x)) = x := by
  obtain ⟨hl,he⟩ := h.choose_spec
  have hm : Coefficient.mesh = 1125899906842624 := by norm_num [Coefficient.mesh]
  rw [abs_le] at hl
  rw [encodeLift,dif_pos h,lift]
  dsimp only
  rw [Int.toNat_of_nonneg (by omega),add_sub_cancel_right]
  exact he.symm

variable {M : ℕ}

def enc3 (T : GateFit.Triple M) : Probe3 M :=
  ⟨encodeCircle ∘ T.f,encodeCircle ∘ T.g,encodeCircle ∘ T.h⟩

def encCorr (T : Charts M (GateFit.Triple M)) : Corr M :=
  ⟨enc3 ∘ T.x,enc3 ∘ T.y,enc3 ∘ T.s⟩

def encRaw (T : InnerReadout.Raw M) : Raw M := ⟨enc3 T.1,encodeLift T.2⟩

def encReg (P : GateFit.Wire M) : Register M :=
  ⟨encRaw (InnerReadout.sample P),encCorr P.B,
    ⟨encodeLift ∘ P.b.x,encodeLift ∘ P.b.y,encodeLift ∘ P.b.s⟩⟩

theorem probe_rt {T : GateFit.Triple M} (h : TripleGrid T) : (enc3 T).read = T := by
  have hf : (fun n => real (circ (encodeCircle (T.f n)))) = T.f :=
    funext fun n => circle_rt (h n).1
  have hg : (fun n => real (circ (encodeCircle (T.g n)))) = T.g :=
    funext fun n => circle_rt (h n).2.1
  have hh : (fun n => real (circ (encodeCircle (T.h n)))) = T.h :=
    funext fun n => circle_rt (h n).2.2
  simp only [Probe3.read,enc3,Function.comp_apply,hf,hg,hh]

theorem corr_rt {T : Charts M (GateFit.Triple M)} (h : Grid TripleGrid T) :
    readCorr (encCorr T) = T := by
  have hx : (fun n => (enc3 (T.x n)).read) = T.x := funext fun n => probe_rt (h n).1
  have hy : (fun n => (enc3 (T.y n)).read) = T.y := funext fun n => probe_rt (h n).2.1
  have hs : (fun n => (enc3 (T.s n)).read) = T.s := funext fun n => probe_rt (h n).2.2
  simp only [readCorr,encCorr,Function.comp_apply,hx,hy,hs]

theorem reg_rt {P : GateFit.Wire M} (h : WireGrid P) : (encReg P).read = P := by
  have hx : (fun n => real (lift (encodeLift (P.b.x n)))) = P.b.x :=
    funext fun n => lift_rt (h.2.2.2 n).1
  have hy : (fun n => real (lift (encodeLift (P.b.y n)))) = P.b.y :=
    funext fun n => lift_rt (h.2.2.2 n).2.1
  have hs : (fun n => real (lift (encodeLift (P.b.s n)))) = P.b.s :=
    funext fun n => lift_rt (h.2.2.2 n).2.2
  simp only [Register.read,encReg,encRaw,InnerReadout.sample,Function.comp_apply,hx,hy,hs,
    corr_rt h.2.2.1,probe_rt h.1,lift_rt h.2.1]

end LinearTest.Run
