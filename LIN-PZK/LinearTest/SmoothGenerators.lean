import LinearTest.SmoothChart
import LinearTest.DrawGenerators

/-! # Generators of K and the split K_v groups

The index set is independent of the target width and of the splitting
matrix. It admits identity entries, e.g. when a kernel generator vanishes.
-/
noncomputable section
namespace LinearTest.Levi
open Chart ChartsRecovery Matrix
open scoped Matrix
variable {I : Type} {d r s : ℕ}

abbrev Index (I : Type) (d r : ℕ) := I ⊕ Fin d ⊕ (Fin d × Fin r)

def chartGen (a : I → SL d) (r : ℕ) : Index I d r → Block d r
  | .inl k => diag r (a k)
  | .inr (.inl i) => row r (axis i)
  | .inr (.inr (i,j)) => col (slot i (axis j))

def stabilizerGen (a : I → SL d) (v : Matrix (Fin r) (Fin s) ℤ)
    (w : Matrix (Fin s) (Fin r) ℤ) (hw : w*v = 1) :
    Index I d r → stabilizer d v
  | .inl k => ⟨_,diag_stable v (a k)⟩
  | .inr (.inl i) => ⟨_,row_stable v (axis i)⟩
  | .inr (.inr (i,j)) => ⟨_,slot_stable v i (kernelProj_mem v w hw (axis j))⟩

theorem generate_from_labels (hd : 2 ≤ d) (a : I → SL d)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    {G : Type} [Group G] (f : G →* Block d r) (hf : Function.Injective f)
    (u : Index I d r → G) (b : Fin r → Fin r → ℤ)
    (hl : ∀ k, f (u (.inl k)) = diag r (a k))
    (hr : ∀ i, f (u (.inr (.inl i))) = row r (axis i))
    (hc : ∀ i j, f (u (.inr (.inr (i,j)))) = col (slot i (b j)))
    (hB : ∀ g i, ∑ j, (f g).B i j • b j = (f g).B i)
    (hZ : ∀ g, ∑ j, (f g).Z j • b j = (f g).Z) :
    Subgroup.closure (Set.range u) = ⊤ := by
  let H := Subgroup.closure (Set.range u)
  have hu (k) : u k ∈ H := Subgroup.subset_closure ⟨k,rfl⟩
  have hdiag : Subgroup.closure (Set.range a) ≤ (H.map f).comap (diag r) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨_,hu _,hl k⟩
  rw [ha] at hdiag
  let eval : (ℕ → Block d r) →* Block d r :=
    { toFun := fun σ => σ 0, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let S := (H.map f).comap eval
  apply H.eq_top_iff'.mpr
  intro g
  have hm : (fun _ : ℕ => f g) ∈ S :=
    generate_chart hd S (fun l => hdiag (Subgroup.mem_top (l 0)))
      (fun i => ⟨_,hu _,hr i⟩) b (fun i j => ⟨_,hu _,hc i j⟩)
      (fun _ => f g) (fun _ => hB g) (fun _ => hZ g)
  change f g ∈ H.map f at hm
  obtain ⟨x,hx,he⟩ := hm
  exact hf he ▸ hx

theorem chartGen_closure (hd : 2 ≤ d) (a : I → SL d)
    (ha : Subgroup.closure (Set.range a) = ⊤) (r : ℕ) :
    Subgroup.closure (Set.range (chartGen a r)) = ⊤ :=
  generate_from_labels hd a ha (MonoidHom.id _) (fun _ _ e => e) (chartGen a r) axis
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => axis_expand _)
    (fun _ => axis_expand _)

theorem stabilizerGen_closure (hd : 2 ≤ d) (a : I → SL d)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ) (hw : w*v = 1) :
    Subgroup.closure (Set.range (stabilizerGen a v w hw)) = ⊤ :=
  generate_from_labels hd a ha (stabilizer d v).subtype Subtype.val_injective
    (stabilizerGen a v w hw) (fun j => kernelProj v w (axis j))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun g i => projected v w _ (((mem_stabilizer v _).mp g.property).2 i))
    (fun g => projected v w _ (((mem_stabilizer v _).mp g.property).1))

theorem chartThree (r : ℕ) :
    Subgroup.closure (Set.range (chartGen Draw.choose r)) = ⊤ :=
  chartGen_closure (by decide) Draw.choose Draw.choose_generates r

theorem stabilizerThree (v : Matrix (Fin r) (Fin s) ℤ)
    (w : Matrix (Fin s) (Fin r) ℤ) (hw : w*v = 1) :
    Subgroup.closure (Set.range (stabilizerGen Draw.choose v w hw)) = ⊤ :=
  stabilizerGen_closure (by decide) Draw.choose Draw.choose_generates v w hw

end LinearTest.Levi
