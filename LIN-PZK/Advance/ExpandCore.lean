import Advance.ExpandAll

/-! # Large invariant expanding core after equivariant edits

Use the largest maximizer of h |S| / 4 - cut(S) on sets of mass ≤ 2/3.
The larger cap avoids a separate argument for sets near half the core. -/
noncomputable section
namespace LinearTest.Expand.Core
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {I Y : Type} [Fintype I] [Fintype Y] (σ : I → Perm Y) {h ε : ℝ}

theorem cross_mono {S T U V : Set Y} (hs : S ⊆ U) (ht : T ⊆ V) :
    across σ S T ≤ across σ U V := by
  refine sum_le_sum fun i _ => mono ?_
  exact fun x hx => ⟨hs hx.1,ht hx.2⟩

theorem submodular (S T : Set Y) :
    cut σ (S ∪ T) + cut σ (S ∩ T) ≤ cut σ S + cut σ T := by
  have hd : Disjoint S (T \ (S ∩ T)) :=
    Set.disjoint_left.mpr fun _ hs ht => ht.2 ⟨hs,ht.1⟩
  have hu : S ∪ (T \ (S ∩ T)) = S ∪ T := by ext; simp
  have hs := cut_split σ hd
  rw [hu] at hs
  have ht := cut_diff σ (Set.inter_subset_right (s:=S) (t:=T))
  linarith only [hs,ht,
    cross_mono σ (Set.inter_subset_left (s:=S) (t:=T)) (Set.Subset.rfl (s:=T \ (S ∩ T))),
    cross_mono σ (Set.Subset.rfl (s:=T \ (S ∩ T))) (Set.inter_subset_left (s:=S) (t:=T))]

def score (h : ℝ) (S : Set Y) := h/4 * density S - cut σ S

theorem super_score (S T : Set Y) :
    score σ h S + score σ h T ≤ score σ h (S ∪ T) + score σ h (S ∩ T) := by
  have hd : Disjoint S (T \ (S ∩ T)) :=
    Set.disjoint_left.mpr fun _ hs ht => ht.2 ⟨hs,ht.1⟩
  have hu : S ∪ (T \ (S ∩ T)) = S ∪ T := by ext; simp
  have hd' := density_union hd
  rw [hu] at hd'
  have ht := split (Set.inter_subset_right (s:=S) (t:=T))
  unfold score
  linarith only [submodular σ S T,congrArg (fun x => h*x) hd',congrArg (fun x => h*x) ht]

theorem score_pull (s : Perm Y) (hc : ∀ i x, σ i (s x) = s (σ i x)) (S : Set Y) :
    score σ h (s ⁻¹' S) = score σ h S := by
  rw [score,score,pull_perm]
  congr 1
  apply sum_congr rfl
  intro i _
  have he : boundary (σ i) (s ⁻¹' S) = s ⁻¹' (boundary (σ i) S) := by
    ext x
    change (s x ∈ S ∧ s (σ i x) ∉ S) ↔ (s x ∈ S ∧ σ i (s x) ∉ S)
    rw [hc]
  rw [he,pull_perm]

def Approx (h ε : ℝ) : Prop :=
  ∀ S : Set Y, h * min (density S) (1-density S) ≤ cut σ S + ε

theorem small (hh : 0 < h) (he : Approx σ h ε) {S : Set Y} (hs : density S ≤ 2/3)
    (hp : 0 ≤ score σ h S) : density S ≤ 4*ε/h := by
  have ha : density S/2 ≤ min (density S) (1-density S) :=
    le_min (by linarith [density_nonneg S]) (by linarith)
  have hb := (mul_le_mul_of_nonneg_left ha hh.le).trans (he S)
  rw [le_div_iff₀ hh]
  unfold score at hp
  linarith

set_option maxHeartbeats 700000 in
theorem invariant_core [Nonempty Y] (hh : 0 < h) (he : Approx σ h ε)
    (ht : 4*ε/h ≤ 1/6) (B : Set Y) (hb : density B ≤ 2/3) (hz : cut σ B = 0) :
    ∃ R : Set Y, R.Nonempty ∧ R ⊆ Bᶜ ∧ 1-density R ≤ 4*ε/h ∧
      Inner σ (h/4) R ∧
      ∀ s : Perm Y, (∀ i x, σ i (s x) = s (σ i x)) →
        (∀ x, x ∈ B ↔ s x ∈ B) → ∀ x, x ∈ R ↔ s x ∈ R := by
  let K := univ.filter (fun S : Set Y => B ⊆ S ∧ density S ≤ 2/3)
  have mem (S : Set Y) : S ∈ K ↔ B ⊆ S ∧ density S ≤ 2/3 := by simp [K]
  have hB : B ∈ K := (mem B).mpr ⟨Set.Subset.rfl,hb⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image K (score σ h) ⟨B,hB⟩
  let M := K.filter (fun S => score σ h S = score σ h T)
  have top (S : Set Y) : S ∈ M ↔ S ∈ K ∧ score σ h S = score σ h T := mem_filter
  obtain ⟨S,hS,hd⟩ := exists_max_image M density ⟨T,(top T).mpr ⟨hT,rfl⟩⟩
  have hs := (mem S).mp ((top S).mp hS).1
  have hs' := ((top S).mp hS).2
  have h0 : 0 ≤ score σ h T := by
    apply le_trans _ (hmax B hB)
    rw [score,hz,sub_zero]
    exact mul_nonneg (by positivity) (density_nonneg _)
  have hsmall (U) (hu : U ∈ M) : density U ≤ 4*ε/h :=
    small σ hh he ((mem U).mp ((top U).mp hu).1).2 (by rwa [((top U).mp hu).2])
  have hsd := hsmall S hS
  have hle := hsd.trans ht
  have largest (U) (hu : U ∈ M) : U ⊆ S := by
    have hd' := (hsmall U hu).trans ht
    have hu' : S ∪ U ∈ K := (mem _).mpr ⟨hs.1.trans Set.subset_union_left,
      (density_union_bound (Set.Subset.rfl (s:=S ∪ U))).trans (by linarith)⟩
    have hi : S ∩ U ∈ K := (mem _).mpr ⟨Set.subset_inter hs.1
      ((mem U).mp ((top U).mp hu).1).1,(mono Set.inter_subset_left).trans hs.2⟩
    have hu'' : S ∪ U ∈ M := (top _).mpr ⟨hu',le_antisymm (hmax _ hu') (by
      linarith only [hs',((top U).mp hu).2,hmax _ hi,super_score σ (h:=h) S U])⟩
    have heq : S ∪ U ⊆ S := by
      intro x hx
      by_contra hn
      have hpos := pos (show ((S ∪ U) \ S).Nonempty from ⟨x,hx,hn⟩)
      linarith only [hpos,hd _ hu'',split (Set.subset_union_left (s:=S) (t:=U))]
    exact Set.subset_union_right.trans heq
  refine ⟨Sᶜ,nonempty (by rw [density_compl];linarith),Set.compl_subset_compl.mpr hs.1,
    by rw [density_compl,sub_sub_cancel]; exact hsd,?_,?_⟩
  · intro A ha hm
    have had : Disjoint S A := Set.disjoint_left.mpr fun x hx hx' => ha hx' hx
    have hsize : density (S ∪ A) ≤ 2/3 := by
      rw [density_union had]
      rw [density_compl] at hm
      linarith
    have hu := (hmax (S ∪ A) ((mem _).mpr ⟨hs.1.trans Set.subset_union_left,hsize⟩)).trans_eq hs'.symm
    unfold score at hu
    rw [density_union had,mul_add] at hu
    have hd' := cut_diff σ ha
    rw [show Sᶜ \ A = (S ∪ A)ᶜ by ext; simp,cut_compl,cut_compl] at hd'
    rw [show Sᶜ \ A = (S ∪ A)ᶜ by ext; simp]
    linarith only [hu,hd',cut_nn σ A]
  · intro s hc hb' x
    have hin (v : Perm Y) (hv : ∀ i y, σ i (v y) = v (σ i y))
        (hw : ∀ y, y ∈ B ↔ v y ∈ B) : v ⁻¹' S ⊆ S := by
      apply largest
      exact (top _).mpr ⟨(mem _).mpr ⟨fun y hy => hs.1 ((hw y).mp hy),
        by rw [pull_perm];exact hs.2⟩,(score_pull σ v hv S).trans hs'⟩
    constructor
    · exact fun hn hz => hn (hin s hc hb' hz)
    · intro hn hx
      have hv (i : I) (y : Y) : σ i (s⁻¹ y) = s⁻¹ (σ i y) := by
        apply s.injective
        rw [← hc,Perm.apply_inv_self,Perm.apply_inv_self]
      have hw (y : Y) : y ∈ B ↔ s⁻¹ y ∈ B := by
        simpa only [Perm.apply_inv_self] using (hb' (s⁻¹ y)).symm
      apply hn
      exact hin s⁻¹ hv hw (show s x ∈ (s⁻¹ : Perm Y) ⁻¹' S by simpa using hx)

end LinearTest.Expand.Core
