import Advance.AcrossReady
import Advance.ExpandReady

/-! Removing different finite prefixes during free repair must still
produce cores for the same underlying index. Reindexing keeps the
uniform quantifier over all varying choices of labels. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass Expand
open scoped Classical Topology

theorem extend_dep {A : ℕ → Type} [∀ i, Nonempty (A i)]
    {s : ℕ → ℕ} (hs : Function.Injective s) (a : ∀ n, A (s n)) :
    ∃ b : ∀ n, A n, ∀ n, b (s n) = a n := by
  have hx (j : ℕ) : ∃ y : A j, ∀ n, ∀ h : s n = j, cast (congrArg A h) (a n) = y := by
    by_cases hj : ∃ n, s n = j
    · obtain ⟨n,rfl⟩ := hj
      refine ⟨a n,fun m h => ?_⟩
      obtain rfl := hs h
      rfl
    · exact ⟨Classical.arbitrary _,fun n h => (hj ⟨n,h⟩).elim⟩
  choose b hb using hx
  exact ⟨b,fun n => (hb (s n) n rfl).symm⟩

variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    {δ : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    (M : ∀ i, Marks J I (X i) (σ i) (δ i))

private structure Reindexed (h : ℝ) (s : ℕ → ℕ) where
  Z : ℕ → Type
  fin : ∀ n, Fintype (Z n)
  e : ∀ n, X (s n) ↪ Z n
  Y : ∀ n, Set (Z n)
  ne : ∀ n, (Y n).Nonempty
  act : ∀ n, PanelRepair.Free (M (s n)).A ↥(Y n)
  τ : ∀ n, I → Perm ↥(Y n)
  exact_comm : ∀ n j a x, τ n j ((act n).act a x) = (act n).act a (τ n j x)
  expand : ∀ n, Expands (τ n) (h/8)
  ratio : Tendsto (fun n => (Fintype.card (Z n) : ℝ) / Fintype.card (X (s n))) atTop (𝓝 1)
  cover : Tendsto (fun n => density (Y n)) atTop (𝓝 1)
  edit : ∀ j, Tendsto (fun n => density {x : X (s n) |
    ¬∃ hx : e n x ∈ Y n, (τ n j ⟨e n x,hx⟩).val = e n (σ (s n) j x)}) atTop (𝓝 0)
  marks : ∀ a : ∀ n, (M (s n)).A, Tendsto (fun n => density {x : X (s n) |
    ¬∃ hx : e n x ∈ Y n, ((act n).act (a n) ⟨e n x,hx⟩).val =
      e n ((M (s n)).V (a n) x)}) atTop (𝓝 0)

attribute [local instance] Reindexed.fin

variable {M} {h : ℝ} {k : ℕ}

private def later (R : Ready M h k) (m : ℕ) :
    Reindexed M h (fun n => n+m+k) where
  Z n := R.Z (n+m)
  fin n := R.fin (n+m)
  e n := R.e (n+m)
  Y n := R.Y (n+m)
  ne n := R.ne (n+m)
  act n := R.act (n+m)
  τ n := R.τ (n+m)
  exact_comm n := R.exact_comm (n+m)
  expand n := R.expand (n+m)
  ratio := R.ratio.comp (tendsto_add_atTop_nat m)
  cover := R.cover.comp (tendsto_add_atTop_nat m)
  edit j := (R.edit j).comp (tendsto_add_atTop_nat m)
  marks a := by
    obtain ⟨b,hb⟩ := extend_dep (A:=fun n => (M (n+k)).A)
      (s:=fun n => n+m) (fun _ _ he => Nat.add_right_cancel he) a
    simp_rw [← hb]
    exact (R.marks b).comp (tendsto_add_atTop_nat m)

theorem later_ready (R : Ready M h k) {m : ℕ} (hk : k ≤ m) :
    Nonempty (Ready M h m) := by
  have D := later R (m-k)
  have he : (fun n => n+(m-k)+k) = (fun n => n+m) := funext fun n => by omega
  rw [he] at D
  exact ⟨⟨D.Z,D.fin,D.e,D.Y,D.ne,D.act,D.τ,D.exact_comm,D.expand,
    D.ratio,D.cover,D.edit,D.marks⟩⟩

variable {K L : Type} [Fintype L] {Y : ℕ → Type} [∀ i, Fintype (Y i)]
    {c : ℕ → ℝ} {τ : ∀ i, L → Perm (Y i)}
    {N : ∀ i, Marks K L (Y i) (τ i) (c i)} {b : ℝ} {r : ℕ}

theorem common_ready (R : Ready M h k) (S : Ready N b r) :
    Nonempty (Ready M h (max k r)) ∧ Nonempty (Ready N b (max k r)) :=
  ⟨later_ready R (le_max_left _ _),later_ready S (le_max_right _ _)⟩

theorem simultaneous_ready [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    (M : ∀ i, Marks J I (X i) (σ i) (δ i)) (N : ∀ i, Marks K L (Y i) (τ i) (c i))
    (hh : 0 < h) (hb : 0 < b) (he : ∀ i, Expands (σ i) h) (he' : ∀ i, Expands (τ i) b)
    (hd : Tendsto δ atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0)) :
    ∃ k, Nonempty (Ready M h k) ∧ Nonempty (Ready N b k) := by
  obtain ⟨k,⟨R⟩⟩ := ready M hh he hd
  obtain ⟨r,⟨S⟩⟩ := ready N hb he' hc
  exact ⟨max k r,common_ready R S⟩

end LinearTest.Path
