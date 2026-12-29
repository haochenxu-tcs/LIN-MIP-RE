import LinearTest.RepairRound

/-!
# Original panel tests, including three different input corner words

At each original vertex both full affine tests are sampled at uniform
chambers. A retained corner is read from that vertex's original word.
Across a retained edge, its two copies need only approximately agree.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star Chart
open scoped BigOperators Classical

variable {p : ℕ} [Fact p.Prime]

section Star
variable {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Fintype U]
variable (X : W U p → ZMod p)

def violations (w : W U p) :=
  ind (¬AffineWord (fun x => X (x,w.2))) +
  ind (¬AffineWord (fun y => X (w.1,y,w.2.2-w.2.1 • w.1+y • w.1)))

def panelTest := (𝔼 w, violations X w)/2

omit [Fintype U] in
theorem violations_nn (w : W U p) : 0 ≤ violations X w :=
  add_nonneg (ind_mem _).1 (ind_mem _).1

theorem panelTest_nn : 0 ≤ panelTest X :=
  div_nonneg (expect_nonneg fun _ _ => violations_nn X _) (by norm_num)

theorem star_loss {M : ℕ} (hm : Fintype.card (W U p) ≤ M) :
    ind (¬Mixed X) ≤ 2 * M * panelTest X := by
  by_cases h : Mixed X
  · rw [ind,if_neg (not_not.mpr h)]
    exact mul_nonneg (by positivity) (panelTest_nn X)
  have hex : ∃ w, 1 ≤ violations X w := by
    by_cases hr : RowWords X
    · have hn : ¬LineWords X := fun hl => h ⟨hr,hl⟩
      unfold LineWords at hn
      push_neg at hn
      obtain ⟨x,u,hx⟩ := hn
      refine ⟨(x,0,u),le_trans ?_ (le_add_of_nonneg_left (ind_mem _).1)⟩
      simp only [zero_smul,sub_zero,ind,if_pos hx,le_refl]
    · unfold RowWords at hr
      push_neg at hr
      obtain ⟨y,z,hy⟩ := hr
      refine ⟨(0,y,z),le_trans ?_ (le_add_of_nonneg_right (ind_mem _).1)⟩
      simp only [ind,if_pos hy,le_refl]
  obtain ⟨w,hw⟩ := hex
  have hh : 1 ≤ ∑ w, violations X w :=
    hw.trans (single_le_sum (f:=violations X) (fun _ _ => violations_nn X _) (mem_univ w))
  have he : 1 ≤ 2 * Fintype.card (W U p) * panelTest X := by
    unfold panelTest
    rw [mul_assoc,← mul_div_assoc,Fintype.card_mul_expect]
    linarith only [hh]
  have hm' : (Fintype.card (W U p):ℝ) ≤ M := by exact_mod_cast hm
  exact (ind_mem _).2.trans (he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm' (by norm_num)) (panelTest_nn X)))

end Star

variable {F V E T : Type} [Fintype F] {G : Flags F V E T}
variable {U : V → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module (ZMod p) (U v)]
  [∀ v, Fintype (U v)] (S : ∀ v, G.Site v p (U v))
variable (X : ∀ v, W (U v) p → ZMod p)

/-- Values outside a given star never occur in incidence samples. -/
def corners (v : V) (t : T) : ZMod p :=
  if h : ∃ i ∈ G.star v, G.tri i = t then X v ((S v).θ h.choose) else 0

omit [∀ v, Fintype (U v)] in
theorem corners_read (v : V) (i : F) (hi : i ∈ G.star v) :
    corners S X v (G.tri i) = X v ((S v).θ i) := by
  have h : ∃ j ∈ G.star v, G.tri j = G.tri i := ⟨i,hi,rfl⟩
  rw [corners,dif_pos h]
  rw [(S v).unique h.choose h.choose_spec.1 i hi h.choose_spec.2]

omit [∀ v, Fintype (U v)] in
theorem corners_valid (v : V) (h : Mixed (X v)) : corners S X v ∈ locals S v :=
  ⟨X v,row_iff.mpr h.1,line_iff.mpr h.2,fun i hi => (corners_read S X v i hi).symm⟩

def panelError (G : Flags F V E T) (X : ∀ v, W (U v) p → ZMod p) :=
  𝔼 i, panelTest (X (G.base i))

def glueError := 𝔼 i, G.disagree (corners S X) i

theorem star_error {M : ℕ} (hM : ∀ v, Fintype.card (W (U v) p) ≤ M) :
    (𝔼 i, ind (¬Mixed (X (G.base i)))) ≤ 2 * M * G.panelError X := by
  unfold panelError
  rw [mul_expect]
  exact expect_le_expect fun _ _ => star_loss _ (hM _)

variable [Fintype V] [Fintype E] [Fintype T] [Nonempty F] {γ η : ℝ}

/-- Explicit correction bound in terms of the original tests. -/
theorem corners_repair {R : E → Frame p T}
    (hp : 12 < p) (hg : 0 < γ) (hg' : 1/(p:ℝ) ≤ γ^2) (he : 0 ≤ η) (he' : η < 1/2)
    (hb : 0 ≤ beta γ η) (hb' : beta γ η < 1/16)
    (hgap : 2*(beta γ η/(1-beta γ η)) + beta γ η < tol/256)
    (hr : ∀ i, R (G.edge (G.swap i)) = R (G.edge i))
    (hfit : ∀ v, (S v).Fits R)
    (hs : ∀ v, Site.Retention (G:=G) (v:=v) (p:=p) (U:=U v) η)
    (hf : G.Full) (h₆ : G.Six) (hc : G.Connected)
    {B M : ℕ} (hB : ∀ v, (G.star v).card ≤ B) (hM : ∀ v, Fintype.card (W (U v) p) ≤ M)
    (herr : 2 * glueError S X + 8 * M * G.panelError X < tol/512) :
    ∃ g ∈ mixedCode S, (𝔼 i, G.mismatch (corners S X) g i) ≤
      (12+2*(B:ℝ)) * glueError S X + (1+4*(B:ℝ)) * (2 * M * G.panelError X) := by
  have hatlas := atlas_of_counts S he' hr hfit hs
  obtain ⟨hu,hcomp,_,hd,ha⟩ := G.local_estimates hatlas hp hg hg' he (by linarith only [he'])
  have hx := star_error (G:=G) X hM
  unfold glueError at herr ⊢
  obtain ⟨g,hm,ht⟩ := G.separate_words hf h₆ hu hc hb hb' (by norm_num [tol]) hgap
    hd hcomp ha hB (corners S X) (fun v => Mixed (X v)) (corners_valid S X)
    (by linarith only [hx,herr])
  exact ⟨g,hm,ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by positivity)))⟩

end LinearTest.Repair.Flags
