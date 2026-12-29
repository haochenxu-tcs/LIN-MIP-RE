import Advance.LineMean

/-! # Tested external signs and uniform commutation on the original coordinates

The external mapping is corrected on the enlarged space, with one common
representation for every tested marginal. Compression is applied only
after obtaining the estimates uniform over the finite group. -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Correction
open scoped Matrix Classical Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096


variable {Z F : ℕ → Type} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    [∀ i, Nonempty (Z i)] [∀ i, Fintype (F i)] [∀ i, Group (F i)]
    {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ}

theorem corrected_shift_anchors
    (C : ∀ i, Subalgebra ℂ (Matrix (Z i) (Z i) ℂ))
    (hc : ∀ i M, M ∈ C i → Mᴴ ∈ C i)
    (hm : ∀ i M, M ∈ C i → ∀ N ∈ C i, Commute M N)
    (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (V : ∀ i, F i → unitaryGroup (Z i) ℂ)
    (Y : Γ → ∀ i, unitaryGroup (Z i) ℂ)
    (hx : Tendsto (fun i => eta (V i)) atTop (𝓝 0))
    (ha : ∀ a ∈ S, Tendsto (fun i => etaAt (V i) (q i a)) atTop (𝓝 0))
    (hy : ∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Y a i) (V i (q i a))) atTop (𝓝 0))
    (hf : ∀ a ∈ S, Frame.Normalizes atTop C (Y a))
    (hb : ∀ a ∈ S, Frame.Normalizes atTop C (fun i => (Y a i)⁻¹)) :
    ∀ ν : ∀ i, F i → ℝ, (∀ i g, 0 ≤ ν i g) → (∀ i, ∑ g, ν i g = 1) →
      Tendsto (fun i => etaLaw (V i) (ν i)) atTop (𝓝 0) →
      (∀ s : ∀ i, unitaryGroup (Z i) ℂ, (∀ i, (s i).val ∈ C i) →
        (∀ i, (s i).val.IsHermitian) →
        ∃ M : ∀ i, F i → Matrix (Z i) (Z i) ℂ, (∀ i g, M i g ∈ C i) ∧
          Tendsto (fun i => ∑ g, ν i g * Internal.delta
            (V i g * s i * (V i g)⁻¹).val (M i g)^2) atTop (𝓝 0)) ∧
      (∀ K : ∀ i, unitaryGroup (Z i) ℂ,
        (∀ a ∈ S, Tendsto (fun i => HS.dist₂ (Y a i * K i) (K i * Y a i)) atTop (𝓝 0)) →
        Tendsto (fun i => ∑ g, ν i g * HS.dist₂
          (V i g * K i) (K i * V i g)^2) atTop (𝓝 0)) := by
  obtain ⟨A,ft,de,r,e,W,hr,hz,hframe,_⟩ := Frame.transfer C hc hm
  obtain ⟨k,R,_,_,hk,hl,_,_,_,_,⟨b,ht,hb'⟩,hcomm⟩ :=
    corrected_points h hS q hq V e W Y hx ha hy
      (fun a h => hframe _ _ (hf a h))
      (fun a h => by simpa only [map_inv] using hframe _ _ (hb a h))
  intro ν hn hv hν
  have he := hl ν hn hv hν
  constructor
  · intro s hs hh
    exact mean_sign (V:=V) (R:=fun i => ⇑(R i)) e W hk hn hv he hr hz s hs hh ht hb'
  · intro K hK
    obtain ⟨d,hd,hd'⟩ := hcomm K hK
    exact mean_comm (V:=V) (R:=fun i => ⇑(R i)) e W hk hn hv he K hd hd'

end LinearTest.Path
