import LinearTest.StarOrbits

/-! # Existence of an invariant terminal pruning run

Every step erases precisely one eligible orbit, with priority given to
vertices. The cardinality argument terminates without a computability
assumption on the choice of orbit.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical
variable {F V E : Type} [Fintype F] (G : Corners F V E)
    {p v e δ : ℝ} {B : Set V} {R : Set E}

def Stable (v e : ℝ) (B : Set V) (R : Set E) :=
  (∀ x ∉ B, G.avg x (fun i => ind (G.missing B R i)) < v) ∧
  (∀ i, ¬ G.missing B R i → G.freq (G.edge i) (fun j => ind (G.lost B R j)) < e)

variable (A : Type) [Group A] [MulAction A V] [MulAction A E]

def Path (p v e δ : ℝ) (B : Set V) (R : Set E) : Prop :=
  Inv A B ∧ Inv A R ∧ G.Reach p v e B R ∧
  ∃ (X : ℕ → Set V) (Y : ℕ → Set E) (k : ℕ),
    X 0 = ∅ ∧ Y 0 = ∅ ∧ X k = B ∧ Y k = R ∧
    (∀ j, j ≤ k → G.Reach p v e (X j) (Y j)) ∧
    (∀ j, j < k → G.Bmass (X (j+1)) + G.Rmass (Y (j+1)) ≤
      G.Bmass (X j) + G.Rmass (Y j) + δ)

variable {G A}

theorem empty_path : G.Path A p v e δ ∅ ∅ :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,.start,fun _ => ∅,fun _ => ∅,0,
    rfl,rfl,rfl,rfl,fun _ _ => .start,by simp⟩

theorem next_path {B' : Set V} {R' : Set E}
    (h : G.Path A p v e δ B R) (hb : Inv A B') (hr : Inv A R')
    (hn : G.Reach p v e B' R')
    (hs : G.Bmass B' + G.Rmass R' ≤ G.Bmass B + G.Rmass R + δ) :
    G.Path A p v e δ B' R' := by
  obtain ⟨_,_,_,X,Y,k,hx,hy,hk,hl,hist,step⟩ := h
  refine ⟨hb,hr,hn,(fun j => if j ≤ k then X j else B'),
    (fun j => if j ≤ k then Y j else R'),k+1,by simp [hx],by simp [hy],by simp,by simp,?_,?_⟩
  · intro j _
    dsimp only
    split
    · exact hist j (by assumption)
    · exact hn
  · intro j hj
    by_cases h' : j < k
    · simpa only [if_pos (show j+1 ≤ k from h'),if_pos h'.le] using step j h'
    have : j = k := by omega
    subst j
    simpa [hk,hl] using hs

theorem enlarge {X : Type} (a : F → X) (B C : Set X) :
    (𝔼 i, ind (a i ∈ B ∪ C)) ≤ (𝔼 i, ind (a i ∈ B)) + (𝔼 i, ind (a i ∈ C)) := by
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => ind_or _ _

variable [MulAction A F] (H : G.Action A)

include H in
theorem add_vertex (h : G.Path A p v e δ B R)
    (hsize : ∀ x, G.Bmass (orb A x) ≤ δ) (x : V)
    (hbad : v ≤ G.avg x (fun i => ind (G.missing B R i))) :
    G.Path A p v e δ (B ∪ orb A x) R := by
  refine next_path h (join_inv h.1 (orb_inv x)) h.2.1
    (.vertices h.2.2.1 Set.subset_union_left ?_) ?_
  · rintro y ⟨hy,hy'⟩
    obtain ⟨a,rfl⟩ := hy.resolve_left hy'
    rwa [H.vert_equiv h.1 h.2.1]
  · have h₁ : G.Bmass (B ∪ orb A x) ≤ G.Bmass B + G.Bmass (orb A x) :=
      enlarge G.base B (orb A x)
    linarith only [h₁,hsize x]

include H in
theorem add_edge (hp : 0 < p) (hv : 0 ≤ v)
    (h : G.Path A p v e δ B R) (hsize : ∀ i, G.Rmass (G.batch A i) ≤ δ)
    (hcap : ∀ i, G.rate {G.edge i} (G.base i) ≤ 1/p)
    (hpri : ∀ x ∉ B, G.avg x (fun i => ind (G.missing B R i)) < v)
    (i : F) (hi : ¬ G.missing B R i)
    (hbad : e ≤ G.freq (G.edge i) (fun j => ind (G.lost B R j))) :
    G.Path A p v e δ B (R ∪ G.batch A i) := by
  have hs := (G.history hp hv h.2.2.1).1
  have hm : G.Symm (R ∪ G.batch A i) :=
    fun j => or_congr (hs j) (H.batch_symm i j)
  have hm' : ¬ G.missing B R (G.swap i) := by
    unfold missing at hi ⊢
    rw [hs i,head_swap,show G.base (G.swap i) = G.head i from rfl]
    tauto
  refine next_path h h.1 (join_inv h.2.1 (join_inv (orb_inv _) (orb_inv _)))
    (.edges h.2.2.1 Set.subset_union_left hm hpri ?_ ?_ ?_) ?_
  · rintro j ⟨hj,hj'⟩
    have hu (k : F) (hk : ¬ G.missing B R k) (hj : G.edge j ∈ orb A (G.edge k)) :
        ¬ G.missing B R j := by
      obtain ⟨a,ha⟩ := hj
      rw [← H.edge] at ha
      have he := (H.missing h.1 h.2.1 a k).not.mpr hk
      unfold missing at he ⊢
      rw [ha,G.edge_base ha,show G.head (a • k) = G.head j from G.edge_head ha] at he
      exact he
    exact (hj.resolve_left hj').elim (hu _ hi) (hu _ hm')
  · rintro z ⟨hz,hz'⟩
    rcases hz.resolve_left hz' with ⟨a,rfl⟩|⟨a,rfl⟩
    · rwa [H.edge_equiv h.1 h.2.1]
    · rwa [H.edge_equiv h.1 h.2.1,H.edge_reverse hs]
  · intro x
    rw [show (R ∪ G.batch A i) \ R = G.batch A i \ R by ext;simp]
    exact H.cap hp hcap i x R
  · have h₁ : G.Rmass (R ∪ G.batch A i) ≤ G.Rmass R + G.Rmass (G.batch A i) :=
      enlarge G.edge R (G.batch A i)
    linarith only [h₁,hsize i]

include H in
theorem run [Fintype V] [Fintype E] (hp : 0 < p) (hv : 0 ≤ v)
    (hcap : ∀ i, G.rate {G.edge i} (G.base i) ≤ 1/p)
    (hvertex : ∀ x, G.Bmass (orb A x) ≤ δ)
    (hedge : ∀ i, G.Rmass (G.batch A i) ≤ δ) (e : ℝ) :
    ∃ B R, G.Path A p v e δ B R ∧ G.Stable v e B R := by
  let S : Set (Set V × Set E) := {s | G.Path A p v e δ s.1 s.2}
  obtain ⟨⟨B,R⟩,h,hmax⟩ := S.toFinite.exists_maximal_wrt id S ⟨(∅,∅),empty_path⟩
  change G.Path A p v e δ B R at h
  have hpri (x : V) (hx : x ∉ B) : G.avg x (fun i => ind (G.missing B R i)) < v := by
    by_contra! hbad
    have he : (B,R) = (B ∪ orb A x,R) := hmax _ (add_vertex H h hvertex x hbad)
      ⟨Set.subset_union_left,le_rfl⟩
    have hb := congrArg Prod.fst he
    exact hx (by change B = B ∪ orb A x at hb; rw [hb];exact Or.inr (own x))
  refine ⟨B,R,h,hpri,?_⟩
  intro i hi
  by_contra! hbad
  have he : (B,R) = (B,R ∪ G.batch A i) :=
    hmax _ (add_edge H hp hv h hedge hcap hpri i hi hbad) ⟨le_rfl,Set.subset_union_left⟩
  have hr : R = R ∪ G.batch A i := congrArg Prod.snd he
  exact hi (Or.inl (by rw [hr];exact Or.inr (Or.inl (own _))))

end LinearTest.Pruning.Corners
