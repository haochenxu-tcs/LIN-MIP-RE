import LinearTest.TestMarginal

/-!
# Bounding external occurrences by the uncompiled query marginals (P G.3)

A tape has a fixed finite list of optional external queries. Each external
letter of the original ports is drawn from this list. Expansion, inversion
and multiplication by the phase cannot introduce another external label.
-/

noncomputable section
namespace LinearTest.Test
open Finset Filter Parity Correction
open scoped BigOperators Topology Classical

variable {I F J : Type} {n L t : ℕ} {y : I} {v : Bits t → Test I}

private theorem poly_all {p : ℕ} (P : I → Prop) (hy : P y) (l : List (W I × ZMod p))
    (hl : ∀ a ∈ l, ∀ z ∈ a.1, P z.1) : ∀ z ∈ poly y l, P z.1 := by
  intro z hz
  obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact hl a ha z hz
    · obtain rfl := (List.mem_replicate.mp hz).2
      exact hy
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact hl a ha b (List.mem_reverse.mp hb)

variable (p : ℕ) [Fact p.Prime]

private theorem subsets_all (P : I → Prop) (l : List (Port I))
    (hl : ∀ a ∈ l, ∀ z ∈ a.1, P z.1) :
    ∀ a ∈ subsets p l, ∀ z ∈ a.1, P z.1 := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    rcases a with ⟨w,b⟩
    specialize ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    rw [subsets]
    intro c hc
    rcases List.mem_append.mp hc with hc|hc <;>
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    · exact ih a ha
    · intro z hz
      rcases List.mem_append.mp hz with hw | hu
      · exact hl _ List.mem_cons_self z hw
      · exact ih a ha z hu

/-- Every compiled label is either the phase label or a label from a
source word. This statement includes the words in raw relation tests. -/
theorem compile_all (P : I → Prop) (hy : P y) (u : Test I)
    (hu : ∀ w ∈ reads (fun _ => true) u, ∀ z ∈ w, P z.1) :
    ∀ z ∈ compile p y u, P z.1 := by
  cases u with
  | raw w => exact hu w (by simp [reads])
  | mask l =>
    apply poly_all P hy
    apply subsets_all p P
    intro a ha
    exact hu a.1 (List.mem_map.mpr ⟨a,ha,rfl⟩)
  | second a b =>
    apply poly_all P hy
    have ha := hu a (by simp [reads])
    have hb := hu b (by simp [reads])
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl)
    · intro z hz
      exact (List.mem_append.mp hz).elim (ha z) (hb z)
    · exact ha
    · exact hb
    · simp

variable [Fintype J]

private theorem tally_bound (σ : I → Option F) (q : J → Option F) (w : W I) (h : F)
    (hc : ∀ a ∈ w, σ a.1 = some h → ∃ j, q j = some h) :
    tally σ w h ≤ w.length * ∑ j, if q j = some h then (1:ℝ) else 0 := by
  have hn (j : J) : 0 ≤ if q j = some h then (1:ℝ) else 0 := by split <;> norm_num
  induction w with
  | nil => simp [tally]
  | cons a w ih =>
    specialize ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine add_le_add ?_ ih
    dsimp only
    by_cases ha : σ a.1 = some h
    · obtain ⟨j,hj⟩ := hc a List.mem_cons_self ha
      rw [if_pos ha]
      simpa only [if_pos hj] using
        single_le_sum (s := univ) (fun j _ => hn j) (mem_univ j)
    · rw [if_neg ha]
      exact sum_nonneg fun j _ => hn j

theorem occurrence_bound (σ : I → Option F) (q : J → Bits t → Option F) (ν : J → F → ℝ)
    (hy : σ y = none) (hn : ∀ z, Bounded n L (v z))
    (hc : ∀ z, ∀ w ∈ reads (fun _ => true) (v z), ∀ a ∈ w,
      ∀ h, σ a.1 = some h → ∃ j, q j z = some h)
    (hν : ∀ j h, (𝔼 z, if q j z = some h then (1:ℝ) else 0) ≤ ν j h) (h : F) :
    occurrence σ p y v h ≤ bound p n L * ∑ j, ν j h := by
  have hd (z : Bits t) :
      tally σ (compile p y (v z)) h ≤
        bound p n L * ∑ j, if q j z = some h then (1:ℝ) else 0 := by
    refine (tally_bound σ (fun j => q j z) _ h ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (compile_length p y _ (hn z))) ?_)
    · exact compile_all p (fun a => σ a = some h → ∃ j, q j z = some h)
        (by simp [hy]) (v z) (fun w hw a ha => hc z w hw a ha h)
    · exact sum_nonneg fun j _ => by split <;> norm_num
  have ht := expect_le_expect (s := univ) (fun z _ => hd z)
  rw [← mul_expect,expect_sum_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hν j h) (Nat.cast_nonneg _))

end LinearTest.Test
