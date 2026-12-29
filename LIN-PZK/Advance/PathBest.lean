import Advance.PathLabels
import Advance.AcrossBasic

/-! # Canonical transport on labels by minimizing the intertwining error -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset ChartsRecovery Expand ExpanderMass
open scoped Classical Topology

theorem diagonal {D : ℕ → Type} [∀ i, Nonempty (D i)] {P : ∀ i, D i → Prop}
    (h : ∀ x : ∀ i, D i, ∀ᶠ i in atTop, P i (x i)) :
    ∀ᶠ i in atTop, ∀ x, P i x := by
  have test (i) : ∃ x, P i x → ∀ y, P i y := by
    by_cases hi : ∀ y, P i y
    · exact ⟨Classical.arbitrary _,fun _ => hi⟩
    push_neg at hi
    obtain ⟨y,hy⟩ := hi
    exact ⟨y,fun h => (hy h).elim⟩
  choose x hx using test
  exact (h x).mono hx

theorem diagonal₂ {D E : ℕ → Type} [∀ i, Nonempty (D i)] [∀ i, Nonempty (E i)]
    {P : ∀ i, D i → E i → Prop}
    (h : ∀ (x : ∀ i, D i) (y : ∀ i, E i), ∀ᶠ i in atTop, P i (x i) (y i)) :
    ∀ᶠ i in atTop, ∀ x y, P i x y :=
  diagonal fun x => diagonal (fun y => h x y)

section
variable {X Y Z : Type} [Fintype X] (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z)
  (L : Slot X) (M : Slot Y)

def best (x : L.H) : M.H :=
  (exists_min_image univ (fun y => metric e f U (L.u x) (M.u y)) univ_nonempty).choose

theorem best_error (x : L.H) (y : M.H) :
    metric e f U (L.u x) (M.u (best e f U L M x)) ≤ metric e f U (L.u x) (M.u y) :=
  (exists_min_image univ (fun y => metric e f U (L.u x) (M.u y)) univ_nonempty).choose_spec.2 y
    (mem_univ _)

end

variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {L : ∀ i, Slot (X i)} {M : ∀ i, Slot (Y i)}

abbrev Family (L : ∀ i, Slot (X i)) (M : ∀ i, Slot (Y i)) := ∀ i, (L i).H → (M i).H

abbrev transport (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i) (U : ∀ i, Perm (Z i))
    (L : ∀ i, Slot (X i)) (M : ∀ i, Slot (Y i)) : Family L M :=
  fun i => best (e i) (f i) (U i) (L i) (M i)

def Carries (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i) (U : ∀ i, Perm (Z i))
    (L : ∀ i, Slot (X i)) (M : ∀ i, Slot (Y i)) (θ : Family L M) : Prop :=
  ∀ x : Labels L, Square e f U (maps L x) (maps M (fun i => θ i (x i)))

theorem best_carries (h : ∀ x : Labels L, ∃ y, Square e f U (maps L x) (maps M y)) :
    Carries e f U L M (transport e f U L M) := by
  intro x
  obtain ⟨y,hy⟩ := h x
  exact ⟨hy.link,squeeze_zero (fun _ => density_nonneg _)
    (fun i => best_error (e i) (f i) (U i) (L i) (M i) (x i) (y i)) hy.comm⟩

variable {θ : Family L M}

theorem Carries.uniform (h : Carries e f U L M θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x, metric (e i) (f i) (U i) ((L i).u x) ((M i).u (θ i x)) < ε := by
  apply diagonal
  intro x
  exact (h x).comm.eventually_lt_const he

theorem Carries.injective {I : Type} [Fintype I] {σ : ∀ i, I → Perm (X i)}
    (h : Carries e f U L M θ) (hs : Sound σ L) :
    ∀ᶠ i in atTop, Function.Injective (θ i) := by
  have htest : ∀ᶠ i in atTop, ∀ x y, θ i x = θ i y → x = y := by
    apply diagonal₂
    intro x y
    let v : Labels L := fun i => if θ i (x i) = θ i (y i) then y i else x i
    have he : ∀ i, θ i (x i) = θ i (v i) := by
      intro i
      unfold v
      split <;> first | assumption | rfl
    have hv := h v
    simp_rw [← he] at hv
    filter_upwards [hs.sep x v ((h x).source hv)] with i hi
    intro he'
    simpa only [v,if_pos he'] using hi
  exact htest.mono fun i hi => fun _ _ => hi _ _

theorem Carries.identity (e : ∀ i, X i ↪ Z i) (L : ∀ i, Slot (X i)) :
    Carries e e (fun _ => 1) L L (fun _ x => x) := fun _ => Square.identity _ _

end LinearTest.Path
