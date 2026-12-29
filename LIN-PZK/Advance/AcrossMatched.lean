import Advance.AcrossMarks

/-! # Simultaneous repaired transport for any matched pair.
The isomorphism is an isomorphism of the actual acting groups. For every
compatible enlargement of the whole ambient set it transports all labels
uniformly. A concrete enlargement is supplied as a corollary. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery PanelRepair Expand
open scoped Classical Topology
set_option maxHeartbeats 110000

variable {X Y Z T : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {L : ∀ i, Slot (X i)} {F : ∀ i, Slot (Y i)}
    {J K I I' : Type} [Fintype I] [Fintype I']
    {d c : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)} {τ : ∀ i, I' → Perm (Y i)}
    (M : ∀ i, Marks J I (X i) (σ i) (d i))
    (N : ∀ i, Marks K I' (Y i) (τ i) (c i))
    (u : ∀ n, (M n).A ≃* twoCenter (L n).H)
    (v : ∀ n, (N n).A ≃* twoCenter (F n).H)
    (hu : ∀ n x, (M n).V x = (L n).u (u n x).val)
    (hv : ∀ n y, (N n).V y = (F n).u (v n y).val)

variable {h b : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hx : ∀ i, Expands (σ i) h) (hy : ∀ i, Expands (τ i) b)
    (hd : Tendsto d atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))

include hu hv hh hb hx hy hd hc

theorem Matched.free_cores (hm : Matched e f U L F) :
    ∃ (k : ℕ) (R : Ready M h k) (S : Ready N b k) (φ : Morph M N k),
      Induces M N u v (transport e f U L F) φ ∧
      ∀ {T : ℕ → Type} (D : Padding (fun i => e (i+k)) (fun i => f (i+k)) R.e S.e T)
        (U' : ∀ i, Perm (T i)), (∀ i z, U' i (D.old i z) = D.old i (U (i+k) z)) →
        Link (D.left R.z) (D.right S.z) U' ∧
        (∀ a : ∀ i, (M (i+k)).A, Square (D.left R.z) (D.right S.z) U'
          (fun i => (R.act i).perm (a i)) (fun i => (S.act i).perm (φ i (a i)))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ a,
          metric (D.left R.z i) (D.right S.z i) (U' i)
            ((R.act i).perm a) ((S.act i).perm (φ i a)) < ε := by
  obtain ⟨r,⟨R₀⟩,⟨S₀⟩⟩ := simultaneous_ready M N hh hb hx hy hd hc
  obtain ⟨k,hr,φ,hφ⟩ := hm.on_center M N u v r
  obtain ⟨R⟩ := later_ready R₀ hr
  obtain ⟨S⟩ := later_ready S₀ hr
  refine ⟨k,R,S,φ,hφ,?_⟩
  intro T D U' hU
  have hv' := hm.forward.repaired (φ:=φ) (U':=U') M N u v hu hv R S D hU hφ
  exact ⟨(hv' (fun _ => 1)).link,hv',
    fun _ he => hm.forward.repaired_uniform (φ:=φ) (U':=U') M N u v hu hv R S D hU hφ he⟩

end LinearTest.Path
