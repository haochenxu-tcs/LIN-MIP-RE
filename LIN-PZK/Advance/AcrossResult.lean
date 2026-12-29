import Advance.AcrossMatched
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery PanelRepair Expand
open scoped Classical Topology
set_option maxHeartbeats 130000

section Placement
variable {X Y W V Z : ℕ → Type} [∀ i, Fintype (Z i)]
    [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (W i)] [∀ i, Nonempty (V i)]

theorem Padding.realise (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i)
    (α : ∀ i, X i ↪ W i) (β : ∀ i, Y i ↪ V i) (U : ∀ i, Perm (Z i))
    (hα : FullRange α) (hβ : FullRange β) :
    ∃ (T : ℕ → Type) (_ : ∀ i, Fintype (T i))
      (D : Padding e f α β T) (U' : ∀ i, Perm (T i)), FullRange D.old ∧
      (∀ i z, U' i (D.old i z) = D.old i (U i z)) ∧
      (∀ i t, t ∉ Set.range (D.old i) → U' i t = t) ∧
      (∀ i, Disjoint (Set.range (e i)) (Set.range (f i)) →
        Disjoint (Set.range (D.src i)) (Set.range (D.dst i))) := by
  refine ⟨Padding.Space α β Z,fun _ => inferInstance,Padding.pair e f α β,
    Padding.extend α β U,Padding.pair_full e f α β hα hβ,Padding.extend_eq e f α β U,?_,
    Padding.pair_disjoint e f α β⟩
  rintro i (z|w) ht
  · exact (ht ⟨z,rfl⟩).elim
  · rfl

end Placement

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

theorem Matched.with_padding [∀ i, Fintype (Z i)] (hm : Matched e f U L F) :
    ∃ (k : ℕ) (R : Ready M h k) (S : Ready N b k) (φ : Morph M N k),
      Induces M N u v (transport e f U L F) φ ∧
      ∃ (T : ℕ → Type) (_ : ∀ i, Fintype (T i))
        (D : Padding (fun i => e (i+k)) (fun i => f (i+k)) R.e S.e T)
        (U' : ∀ i, Perm (T i)), FullRange D.old ∧
        (∀ i z, U' i (D.old i z) = D.old i (U (i+k) z)) ∧
        (∀ i t, t ∉ Set.range (D.old i) → U' i t = t) ∧
        (∀ i, Disjoint (Set.range (e (i+k))) (Set.range (f (i+k))) →
          Disjoint (Set.range (D.src i)) (Set.range (D.dst i))) ∧
        Link (D.left R.z) (D.right S.z) U' ∧
        (∀ a : ∀ i, (M (i+k)).A, Square (D.left R.z) (D.right S.z) U'
          (fun i => (R.act i).perm (a i)) (fun i => (S.act i).perm (φ i (a i)))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ a,
          metric (D.left R.z i) (D.right S.z i) (U' i)
            ((R.act i).perm a) ((S.act i).perm (φ i a)) < ε := by
  obtain ⟨k,R,S,φ,hφ,ha⟩ := hm.free_cores M N u v hu hv hh hb hx hy hd hc
  haveI : ∀ n, Nonempty (R.Z n) := fun n => ⟨(R.ne n).choose⟩
  haveI : ∀ n, Nonempty (S.Z n) := fun n => ⟨(S.ne n).choose⟩
  obtain ⟨T,hT,D,U',ho,hU,hf,he⟩ := Padding.realise
    (fun i => e (i+k)) (fun i => f (i+k)) R.e S.e (fun i => U (i+k)) R.fullRange S.fullRange
  exact ⟨k,R,S,φ,hφ,T,hT,D,U',ho,hU,hf,he,ha D U' hU⟩

end LinearTest.Path
