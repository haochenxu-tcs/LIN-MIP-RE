import Recovery.TLayer

/-! # Filtrations for two commuting root groups
The words are read from the left for column operations and from the right for
row operations. Counting words does not presume any independence in the ring. -/
noncomputable section
namespace LinearTest.Kazhdan.Upgrade
open RelativeT
open scoped InnerProductSpace

structure Lines (G R : Type) [Group G] [Ring R] (m : ℕ) where
  A : R → G
  B : R → G
  roots : Roots A B
  u : List (Fin m) → R
  s : Fin m → G
  p : G
  q : G
  sA : ∀ i l, Commute (s i) (A (u l))
  sB : ∀ i l, s i * B (u l) = A (u (i::l)) * B (u l) * s i
  pA : ∀ r, p * A r = B r * A r * p
  pB : ∀ r, Commute p (B r)
  qB : ∀ r, q * B r = A r * B r * q
  qA : ∀ r, Commute q (A r)

variable {G R E : Type} [Group G] [Ring R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} (π : G →* E ≃ₗᵢ[ℂ] E)

theorem i_move (g : G) (x y : E) : ⟪π g x,y⟫_ℂ = ⟪x,π g⁻¹ y⟫_ℂ := by
  rw [← (π g).inner_map_map x (π g⁻¹ y),← act_mul,mul_inv_cancel,map_one]; rfl

theorem move_fixed {g h k : G} {x : E} (e : g*h = k*g) (hx : π h x = x) :
    π k (π g x) = π g x := by rw [← act_mul,← e,act_mul,hx]

theorem move_back {g h k : G} {x : E} (e : g*h = k*g) (hx : π k x = x) :
    π h (π g⁻¹ x) = π g⁻¹ x := by
  apply (π g).injective
  rw [← act_mul,e,act_mul,← act_mul π g g⁻¹,mul_inv_cancel,map_one]
  exact hx

theorem move_shear {g h k : G} {x : E} (e : g*h = k*h*g) (ec : Commute g k)
    (hk : π k x = x) (hx : π h x = x) : π h (π g x) = π g x := by
  apply (π k).injective
  rw [move_fixed π ec.eq hk,← act_mul,← act_mul,← e,act_mul,hx]

theorem move_shear_back {g h k : G} {x : E} (e : g*h = k*h*g)
    (hk : π k x = x) (hx : π h x = x) : π h (π g⁻¹ x) = π g⁻¹ x :=
  move_back π e (by rw [act_mul,hx,hk])

theorem orth_proj {U V : Space E} [CompleteSpace V] {x : E}
    (hx : x ∈ Uᗮ) (hp : proj V x ∈ U) : x ∈ Vᗮ := by
  have h := (Submodule.mem_orthogonal' _ _).mp hx _ hp
  have he : proj V x = 0 := inner_self_eq_zero.mp ((proj_pair V x (proj_mem V x)).trans h)
  rw [Submodule.mem_orthogonal']
  intro y hy
  rw [← proj_pair V x hy,he,inner_zero_left]

namespace Lines
variable (L : Lines G R m)

def base (n : ℕ) : Set G := {g | ∃ l, l.length < n ∧ (g = L.A (L.u l) ∨ g = L.B (L.u l))}
def plus (n : ℕ) (D : R → G) : Set G :=
  L.base n ∪ {g | ∃ l, l.length = n ∧ g = D (L.u l)}
def pick (n : ℕ) (i : Fin m) : Set G := {g | ∃ l, l.length = n ∧ g = L.A (L.u (i::l))}
def part (n k : ℕ) : Set G :=
  L.base (n+1) ∪ {g | ∃ i : Fin m, i.val < k ∧ g ∈ L.pick n i}

abbrev S (n : ℕ) := F π (L.base n)
abbrev U (n : ℕ) := F π (L.plus n L.A)
abbrev V (n : ℕ) := F π (L.plus n L.B)
abbrev J (n k : ℕ) := F π (L.part n k)
abbrev P (n : ℕ) (i : Fin m) := F π (L.pick n i)

theorem memS {n : ℕ} {x : E} : x ∈ L.S π n ↔ ∀ l, l.length < n →
    π (L.A (L.u l)) x = x ∧ π (L.B (L.u l)) x = x := by
  rw [F_iff]
  refine ⟨fun h l hl => ⟨h _ ⟨l,hl,.inl rfl⟩,h _ ⟨l,hl,.inr rfl⟩⟩,?_⟩
  rintro h _ ⟨l,hl,rfl|rfl⟩
  · exact (h l hl).1
  · exact (h l hl).2

theorem memPlus {n : ℕ} {x : E} {D : R → G} :
    x ∈ F π (L.plus n D) ↔ x ∈ L.S π n ∧ ∀ l, l.length = n → π (D (L.u l)) x = x := by
  rw [F_iff,F_iff]
  refine ⟨fun h => ⟨fun g hg => h g (.inl hg),fun l hl => h _ (.inr ⟨l,hl,rfl⟩)⟩,?_⟩
  rintro ⟨h,h'⟩ g (hg|⟨l,hl,rfl⟩)
  · exact h g hg
  · exact h' l hl

theorem memP {n : ℕ} {x : E} {i : Fin m} :
    x ∈ L.P π n i ↔ ∀ l, l.length = n → π (L.A (L.u (i::l))) x = x := by
  rw [F_iff]
  refine ⟨fun h l hl => h _ ⟨l,hl,rfl⟩,?_⟩
  rintro h _ ⟨l,hl,rfl⟩
  exact h l hl

theorem memJ {n k : ℕ} {x : E} : x ∈ L.J π n k ↔ x ∈ L.S π (n+1) ∧
    ∀ i : Fin m, i.val < k → x ∈ L.P π n i := by
  rw [F_iff,F_iff]
  refine ⟨fun h => ⟨fun g hg => h g (.inl hg),
    fun i hi => (F_iff π).mpr fun g hg => h g (.inr ⟨i,hi,hg⟩)⟩,?_⟩
  rintro ⟨h,h'⟩ g (hg|⟨i,hi,hg⟩)
  · exact h g hg
  · exact (F_iff π).mp (h' i hi) g hg

theorem SS (n : ℕ) : L.S π (n+1) ≤ L.S π n :=
  fun _ hx => (L.memS π).mpr fun l hl => (L.memS π).mp hx l (by omega)
theorem SU (n : ℕ) : L.S π (n+1) ≤ L.U π n :=
  fun _ hx => (L.memPlus π).mpr ⟨L.SS π n hx,
    fun l hl => ((L.memS π).mp hx l (by omega)).1⟩
theorem US (n : ℕ) : L.U π n ≤ L.S π n := fun _ hx => ((L.memPlus π).mp hx).1
theorem JJ (n i : ℕ) : L.J π n (i+1) ≤ L.J π n i :=
  fun _ hx => (L.memJ π).mpr ⟨((L.memJ π).mp hx).1,
    fun j hj => ((L.memJ π).mp hx).2 j (by omega)⟩
theorem JS (n i : ℕ) : L.J π n i ≤ L.S π (n+1) := fun _ hx => ((L.memJ π).mp hx).1
theorem UJ (n i : ℕ) : L.U π (n+1) ≤ L.J π n i := by
  intro x hx
  obtain ⟨h,h'⟩ := (L.memPlus π).mp hx
  exact (L.memJ π).mpr ⟨h,fun j _ => (L.memP π).mpr fun l hl => h' (j::l) (by simp [hl])⟩
theorem J0 (n : ℕ) : L.J π n 0 = L.S π (n+1) := by
  exact le_antisymm (L.JS π n _) (fun _ hx => (L.memJ π).mpr ⟨hx,by simp⟩)
theorem Jm (n : ℕ) : L.J π n m = L.U π (n+1) := by
  refine le_antisymm ?_ (L.UJ π n m)
  intro x hx
  obtain ⟨h,h'⟩ := (L.memJ π).mp hx
  refine (L.memPlus π).mpr ⟨h,?_⟩
  rintro (_|⟨j,l⟩) hl
  · simp at hl
  · exact (L.memP π).mp (h' j j.isLt) _ (by simpa using hl)

theorem comm {g h : G} (hg : g ∈ both L.A L.B) (hh : h ∈ both L.A L.B) : Commute g h := by
  rcases hg with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases hh with ⟨y,rfl⟩|⟨y,rfl⟩
  · show L.A x * L.A y = L.A y * L.A x
    rw [L.roots.addA,L.roots.addA,add_comm]
  · exact L.roots.comm x y
  · exact (L.roots.comm y x).symm
  · show L.B x * L.B y = L.B y * L.B x
    rw [L.roots.addB,L.roots.addB,add_comm]

theorem base_sub (n : ℕ) : L.base n ⊆ both L.A L.B := by
  rintro _ ⟨l,_,rfl|rfl⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
theorem pick_sub (n : ℕ) (i : Fin m) : L.pick n i ⊆ both L.A L.B := by
  rintro _ ⟨l,_,rfl⟩
  exact .inl ⟨_,rfl⟩
theorem plus_sub {D : R → G} (n : ℕ) (h : D = L.A ∨ D = L.B) : L.plus n D ⊆ both L.A L.B := by
  rintro g (hg|⟨l,_,rfl⟩)
  · exact L.base_sub n hg
  rcases h with rfl|rfl
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
theorem part_sub (n k : ℕ) : L.part n k ⊆ both L.A L.B := by
  rintro g (hg|⟨i,_,hg⟩)
  · exact L.base_sub _ hg
  · exact L.pick_sub _ i hg

end Lines
end LinearTest.Kazhdan.Upgrade
