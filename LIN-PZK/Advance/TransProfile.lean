import LinearTest.BitDecode
import LinearTest.ExpanderMass

/-! # Ordered masks on a finite cell and on the repaired patch
One shift bound per label suffices. Neither the comparison map
nor the native shifts are required to be equivariant. -/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv ExpanderMass Finset
open scoped BigOperators Classical
variable {B X Ω : Type} [CommGroup B] {p k : ℕ} [Fact p.Prime] {ε s δ : ℝ}

def checkMask (f : X → ZMod p) (V : B → Perm X) (t : List (B × Bool)) : X → ZMod p :=
  observed f (t.map (fun a => (a.1,a.2,V (a.1⁻¹))))

private theorem normalize_mask {a b d m : ℕ}
    (h : a + d ≤ 2 ^ k * (b + d))
    (hb : (b:ℝ) / m ≤ ε) (hd : (d:ℝ) / m ≤ ε) :
    (a:ℝ) / m ≤ (2:ℝ)^k * (ε+ε) := by
  have h₁ : a ≤ 2 ^ k * (b + d) := (Nat.le_add_right _ d).trans h
  have h₂ : (a:ℝ) ≤ (2:ℝ)^k * (b + (d:ℝ)) := by exact_mod_cast h₁
  refine (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg m)).trans ?_
  rw [mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add hb hd) (by positivity)

variable (P : Patch Ω B p) (j : Fin P.size → X) (f : X → ZMod p)
    (V : B → Perm X) (t : List (B × Bool))

theorem compare_mask (hk : t.length ≤ k)
    (hcol : (ham (f ∘ j) P.g : ℝ) / P.size ≤ ε)
    (hshift : ∀ a, (ham (V a ∘ j) (j ∘ P.τ a) : ℝ) / P.size ≤ ε) :
    (ham (checkMask f V t ∘ j) (mask (pull _ P.τ) t P.g) : ℝ) / P.size ≤
      (2:ℝ)^k * (ε+ε) := by
  let q : Query B X := t.map (fun a => (a.1,a.2,V (a.1⁻¹)))
  let S := insert ((1:B),true) t.toFinset
  let err := fun a : B × Bool => ham (V (a.1⁻¹) ∘ j) (j ∘ P.τ (a.1⁻¹))
  have hn : S.Nonempty := ⟨_,mem_insert_self ..⟩
  obtain ⟨z,_,hz⟩ := exists_mem_eq_sup S hn err
  have herr : (↑(S.sup err) : ℝ) / P.size ≤ ε := by
    rw [hz]
    exact hshift _
  have hq := pullback_bound j f P.g P.τ q (S.sup err) (fun u hu => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact le_sup (s:=S) (f:=err) (show a ∈ S from
      mem_insert_of_mem (List.mem_toFinset.mpr ha)))
  have hl : q.length = t.length := List.length_map _
  have hp : pattern q = t := by simp [pattern,q,Function.comp_def]
  rw [hp,hl] at hq
  exact normalize_mask (hq.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk))) hcol herr

omit [Fact p.Prime] in
private theorem mask_density {n : ℕ} (u : Fin n → X) (g : X → ZMod p) :
    density (u ⁻¹' {x | g x ≠ 0}) = (ham (g ∘ u) 0 : ℝ) / n := by
  rw [density,Fintype.card_fin]
  congr 2
  apply congrArg Finset.card
  ext i
  simp [ham]

theorem zero_mask [Fintype X]
    (hcol : (ham (f ∘ j) P.g : ℝ) / P.size ≤ ε)
    (hshift : ∀ a, (ham (V a ∘ j) (j ∘ P.τ a) : ℝ) / P.size ≤ ε)
    (hs : ∀ A : Set X, density A ≤ density (j ⁻¹' A) + s) (hsig : sig k P t) :
    density {x | checkMask f V t x ≠ 0} ≤ (2:ℝ)^k * (ε+ε) + s := by
  refine (hs _).trans (add_le_add ?_ le_rfl)
  rw [mask_density]
  have h := compare_mask P j f V t hsig.1 hcol hshift
  rw [hsig.2] at h
  exact h

theorem small_mask (hk : t.length ≤ k)
    (hcol : (ham (f ∘ j) P.g : ℝ) / P.size ≤ ε)
    (hshift : ∀ a, (ham (V a ∘ j) (j ∘ P.τ a) : ℝ) / P.size ≤ ε)
    (hsize : 0 < P.size) (hrel : δ * P.size ≤ P.d)
    (hinv : Invariant (pull _ P.τ) P.code)
    (hmin : Minimum P.code P.d) (hg : P.g ∈ P.code)
    (hs : density (j ⁻¹' {x | checkMask f V t x ≠ 0}) ≤ s)
    (hlt : s + (2:ℝ)^k * (ε+ε) < δ) : sig k P t := by
  rw [mask_density] at hs
  have hm := compare_mask P j f V t hk hcol hshift
  let g := mask (pull _ P.τ) t P.g
  have he := ham_triangle g (checkMask f V t ∘ j) 0
  rw [ham_symm g (checkMask f V t ∘ j)] at he
  have h₁ : (ham g 0 : ℝ) / P.size < δ := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr he)
      (Nat.cast_nonneg _)) ?_
    rw [Nat.cast_add,add_div,add_comm]
    exact (add_le_add hs hm).trans_lt hlt
  have h₂ : 0 < (P.size : ℝ) := Nat.cast_pos.mpr hsize
  have h₃ : ham g 0 < P.d := Nat.cast_lt.mp (((div_lt_iff₀ h₂).mp h₁).trans_le hrel)
  exact ⟨hk,zero_of_small hinv hmin hg h₃⟩

end LinearTest.BitGame
