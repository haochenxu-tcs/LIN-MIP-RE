import Recovery.TLines

/-! # Bounded degree for each element of a finitely generated ring -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open RelativeT
variable {G R E : Type} [Group G] [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ}

def word (v : Fin m → R) (l : List (Fin m)) := (l.map v).prod

theorem word_append (v : Fin m → R) (l k : List (Fin m)) :
    word v (l ++ k) = word v l * word v k := by simp [word]

theorem word_closure (v : Fin m → R) (h : Subring.closure (Set.range v) = ⊤) :
    AddSubgroup.closure (Set.range (word v)) = ⊤ := by
  let W := AddSubgroup.closure (Set.range (word v))
  have hmul (x y : R) (hx : x ∈ W) (hy : y ∈ W) : x*y ∈ W := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨l,rfl⟩ := hx
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨k,rfl⟩ := hy
        exact AddSubgroup.subset_closure ⟨l++k,word_append _ _ _⟩
      | one => rw [mul_zero];exact W.zero_mem
      | mul x y _ _ hx hy => rw [mul_add];exact W.add_mem hx hy
      | inv x _ hx => rw [mul_neg];exact W.neg_mem hx
    | one => rw [zero_mul];exact W.zero_mem
    | mul x y _ _ hx hy => rw [add_mul];exact W.add_mem hx hy
    | inv x _ hx => rw [neg_mul];exact W.neg_mem hx
  let K : Subring R := {
    W with
    one_mem' := AddSubgroup.subset_closure ⟨[],rfl⟩
    mul_mem' := fun {x y} => hmul x y
  }
  have hk : Subring.closure (Set.range v) ≤ K := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact AddSubgroup.subset_closure ⟨[i],by simp [word]⟩
  rw [h] at hk
  exact top_unique fun x _ => hk (Subring.mem_top x)

theorem reverse_closure (v : Fin m → R) (h : Subring.closure (Set.range v) = ⊤) :
    AddSubgroup.closure (Set.range (fun l : List (Fin m) => word v l.reverse)) = ⊤ := by
  refine top_unique ?_
  rw [← word_closure v h]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,rfl⟩
  exact AddSubgroup.subset_closure ⟨l.reverse,by simp⟩

namespace Lines
variable (π : G →* E ≃ₗᵢ[ℂ] E) (L : Lines G R m)

theorem bounded (h : AddSubgroup.closure (Set.range L.u) = ⊤) (r : R) :
    ∃ n : ℕ, ∀ x ∈ L.S π n, π (L.A r) x = x ∧ π (L.B r) x = x := by
  have he : r ∈ AddSubgroup.closure (Set.range L.u) := by rw [h]; exact AddSubgroup.mem_top _
  have h₀ (a : R → G) (ha : ∀ i j, a i*a j = a (i+j)) : a 0 = 1 :=
    mul_left_cancel (show a 0 * a 0 = a 0 * 1 by rw [ha,zero_add,mul_one])
  have hm {i n : ℕ} (h : i ≤ n) : L.S π n ≤ L.S π i :=
    fun _ hx => (L.memS π).mpr fun l hl => (L.memS π).mp hx l (hl.trans_le h)
  induction he using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    exact ⟨l.length+1,fun x hx => (L.memS π).mp hx l (by omega)⟩
  | one =>
    refine ⟨0,fun x _ => ?_⟩
    rw [h₀ L.A L.roots.addA,h₀ L.B L.roots.addB,map_one]
    exact ⟨rfl,rfl⟩
  | mul r s _ _ hr hs =>
    obtain ⟨i,hi⟩ := hr
    obtain ⟨j,hj⟩ := hs
    refine ⟨i+j,fun x hx => ?_⟩
    obtain ⟨ha,hb⟩ := hi x (hm (by omega) hx)
    obtain ⟨hc,hd⟩ := hj x (hm (by omega) hx)
    rw [← L.roots.addA,← L.roots.addB,act_mul,act_mul,hc,hd]
    exact ⟨ha,hb⟩
  | inv r _ hr =>
    obtain ⟨i,hi⟩ := hr
    refine ⟨i,fun x hx => ?_⟩
    obtain ⟨ha,hb⟩ := hi x hx
    constructor
    · apply (π (L.A r)).injective
      rw [← act_mul,L.roots.addA,add_neg_cancel,h₀ L.A L.roots.addA,map_one,ha]
      rfl
    · apply (π (L.B r)).injective
      rw [← act_mul,L.roots.addB,add_neg_cancel,h₀ L.B L.roots.addB,map_one,hb]
      rfl

end Lines
end LinearTest.Kazhdan.Upgrade
