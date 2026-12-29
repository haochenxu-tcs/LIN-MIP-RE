import LinearTest.DrawPlan

/-! # Separating the fixed presentation from the arithmetic queries
An arithmetic source word reads only chart letters and a bit label on
the internal alphabet. The structural coverage checks need be done only
on the structural tape. -/
noncomputable section
namespace LinearTest.Draw.Plan
open Finset Filter Parity Test BitGame Atom
open scoped BigOperators Classical

variable {r k : ℕ} {O : Type}

section
variable (P : Plan r k O) (v : P.Base)

theorem base_le (f : W P.Alphabet → ℝ) (hn : ∀ w, 0 ≤ f w) :
    rawMean v f ≤ 2 * rawMean (P.remaining v) f := by
  unfold remaining sampler
  rw [join_mean]
  suffices rawMean v f / 2 ≤ (𝔼 x, 𝔼 y, rawValue f
      (joinTests (fun y => mix v (joinTests fun z s =>
        run P.H (P.probe (x,y,z)).native s)) y)) by
    exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp this
  apply le_expect univ_nonempty
  intro x _
  change _ ≤ rawMean (joinTests (fun y => mix v (joinTests fun z s =>
        run P.H (P.probe (x,y,z)).native s))) f
  rw [join_mean]
  apply le_expect univ_nonempty
  intro y _
  let q := joinTests fun z s => run P.H (P.probe (x,y,z)).native s
  change rawMean v f / 2 ≤ rawMean (mix v q) f
  rw [mix_mean]
  linarith only [mean_nn f hn q]

def ArithmeticName (j : P.Native) : Prop :=
  (∃ a, j = some (.inl a)) ∨ (∃ b, j = some (.inr (.inl b)))

theorem port_native (w : W (Label (Ground r) P.m)) (b : P.J)
    (a : Name (Label (Ground r) P.m) P.J P.H × Bool) (j : P.Native)
    (ha : a ∈ up (port P.H w b)) (he : regroup a.1 = Sum.inl j) : P.ArithmeticName j := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have h (d : Label (Ground r) P.m)
      (hd : regroup (J := P.J) (H := P.H) (some (.inl d)) = Sum.inl j) :
      P.ArithmeticName j := by
    cases d with
    | inl a => exact Or.inl ⟨a,(Sum.inl.inj hd).symm⟩
    | inr _ => contradiction
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
      exact h d.1 he
    · obtain rfl := List.mem_singleton.mp hx
      exact Or.inr ⟨b,(Sum.inl.inj he).symm⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    exact h e.1 he

theorem live (u : W P.Alphabet → Bool) (j : P.Native)
    (hu : used u (P.remaining v) (.inl j)) :
    used u v (.inl j) ∨ P.ArithmeticName j := by
  obtain ⟨z,w,hw,b,hb⟩ := hu
  let ok (a : Test P.Alphabet) := ∀ w ∈ reads u a, ∀ b, (Sum.inl j,b) ∈ w →
    used u v (.inl j) ∨ P.ArithmeticName j
  suffices ∀ z, ok (P.remaining v z) from this _ w hw b hb
  unfold remaining sampler
  refine join_all (p := ok) ?_
  intro x
  refine join_all ?_
  intro y
  refine mix_all ?_ (join_all ?_)
  · exact fun t w hw b hb => Or.inl ⟨t,w,hw,b,hb⟩
  · intro t s w hw b hb
    dsimp only [run] at hw
    split at hw
    · rw [reads] at hw
      split at hw
      · obtain rfl := List.mem_singleton.mp hw
        simp at hb
      · simp at hw
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      obtain ⟨d,hd,he⟩ := List.mem_map.mp hb
      exact Or.inr (P.port_native _ _ _ _ hd (congrArg Prod.fst he))

end

section
variable {P : ℕ → Plan r k O} {v : ∀ i, (P i).Base}
    {a b : ∀ i, W (P i).Alphabet}

theorem carry_coverage (h : Covered v a b) :
    Covered (fun i => (P i).remaining (v i)) a b := by
  obtain ⟨C,hC⟩ := h
  refine ⟨2 * |C|,?_⟩
  intro i f hn
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (mean_nn f hn (v i))
  have h2 := mul_le_mul_of_nonneg_left ((P i).base_le (v i) f hn) (abs_nonneg C)
  linarith only [h1,h2,hC i f hn]

theorem carry_commutes {a b : ∀ i, (P i).Alphabet} (h : Commutes v a b) :
    Commutes (fun i => (P i).remaining (v i)) a b :=
  carry_coverage (P := P) h

theorem carry_moves {D : Type} {g : D → ∀ i, (P i).Alphabet} {a : ∀ i, (P i).Alphabet}
    (h : Moves v g a) : Moves (fun i => (P i).remaining (v i)) g a := by
  intro j s
  obtain ⟨w,hw⟩ := h j s
  exact ⟨w,carry_coverage (P := P) hw⟩

end
end LinearTest.Draw.Plan
