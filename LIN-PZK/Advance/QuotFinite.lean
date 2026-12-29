import Recovery.HonCyclic
import Recovery.FrQuotient

/-! Finite quotients separating arbitrary finite sets in the actual
coefficient group and ambient elementary group. No residual finiteness
assumption on either of these groups is needed. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace LinearTest.Hon.FiniteImage
open BitGame Matrix Filter Finset
open scoped Classical

def Separates (G : Type) [Group G] : Prop :=
  ∀ D : Finset G, ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q),
    Set.InjOn f D

def RingSeparates (R : Type) [Ring R] : Prop :=
  ∀ D : Finset R, ∃ (S : Type) (_ : Ring S) (_ : Finite S) (f : R →+* S),
    Set.InjOn f D

variable {R G H : Type} [Ring R] [Group G] [Group H]

theorem Separates.pull (f : G →* H) (hf : Function.Injective f)
    (h : Separates H) : Separates G := by
  intro D
  obtain ⟨Q,gQ,hQ,π,hπ⟩ := h (D.image f)
  exact ⟨Q,gQ,hQ,π.comp f,fun x hx y hy e =>
    hf (hπ (mem_image_of_mem f hx) (mem_image_of_mem f hy) e)⟩

theorem Separates.prod (hg : Separates G) (hh : Separates H) : Separates (G × H) := by
  intro D
  obtain ⟨Q,gQ,hQ,π,hπ⟩ := hg (D.image Prod.fst)
  obtain ⟨S,gS,hS,σ,hσ⟩ := hh (D.image Prod.snd)
  refine ⟨Q × S,inferInstance,inferInstance,π.prodMap σ,?_⟩
  intro x hx y hy e
  exact Prod.ext (hπ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (congrArg Prod.fst e))
    (hσ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (congrArg Prod.snd e))

theorem Separates.power (I : Type) [Fintype I] (hg : Separates G) : Separates (I → G) := by
  intro D
  let E := D.biUnion (fun x => univ.image x)
  have e {x : I → G} (hx : x ∈ D) (i : I) : x i ∈ E :=
    mem_biUnion.mpr ⟨x,hx,mem_image_of_mem x (mem_univ i)⟩
  obtain ⟨Q,gQ,hQ,π,hπ⟩ := hg E
  let f : (I → G) →* (I → Q) :=
    ⟨⟨fun x i => π (x i),funext fun _ => map_one π⟩,
      fun x y => funext fun i => map_mul π (x i) (y i)⟩
  exact ⟨I → Q,inferInstance,inferInstance,f,fun x hx y hy he =>
    funext fun i => hπ (e hx i) (e hy i) (congrFun he i)⟩

theorem Separates.groupRing (K : Type) [Ring K] [Finite K] (hg : Separates G) :
    RingSeparates (MonoidAlgebra K G) := by
  intro D
  let E := D.biUnion fun x => x.support
  have e {x : MonoidAlgebra K G} (hx : x ∈ D) : (x.support : Set G) ⊆ E :=
    fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
  obtain ⟨Q,gQ,hQ,π,hπ⟩ := hg E
  have hf : Finite (MonoidAlgebra K Q) :=
    by
      change Finite (Q →₀ K)
      exact Finite.of_injective (fun x : Q →₀ K => (x : Q → K)) (fun _ _ h => Finsupp.ext (congrFun h))
  exact ⟨MonoidAlgebra K Q,inferInstance,hf,MonoidAlgebra.mapDomainRingHom K π,
    fun x hx y hy he => Finsupp.mapDomain_injOn (↑E : Set G) hπ (e hx) (e hy) he⟩

theorem RingSeparates.matrix (I : Type) [Fintype I] [DecidableEq I] (h : RingSeparates R) :
    RingSeparates (Matrix I I R) := by
  intro D
  let E := D.biUnion (fun x => univ.image (fun i : I × I => x i.1 i.2))
  have e {x : Matrix I I R} (hx : x ∈ D) (i j : I) : x i j ∈ E :=
    mem_biUnion.mpr ⟨x,hx,mem_image_of_mem (fun i : I × I => x i.1 i.2) (mem_univ (i,j))⟩
  obtain ⟨S,gS,hS,π,hπ⟩ := h E
  exact ⟨Matrix I I S,inferInstance,inferInstance,π.mapMatrix,fun x hx y hy he =>
    Matrix.ext fun i j => hπ (e hx i j) (e hy i j) (congrFun (congrFun he i) j)⟩

theorem RingSeparates.units (h : RingSeparates R) : Separates Rˣ := by
  intro D
  obtain ⟨S,gS,hS,π,hπ⟩ := h (D.image Units.val)
  exact ⟨Sˣ,inferInstance,inferInstance,Units.map π.toMonoidHom,
    fun x hx y hy he => Units.ext (hπ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (congrArg Units.val he))⟩

theorem block_finite (S I : Type) [Ring S] [Finite S] [Fintype I] [DecidableEq I] :
    Finite (Tag.Block S I) := by
  refine Finite.of_injective (fun t : Tag.Block S I => (t.a,t.s,t.b,t.z)) ?_
  rintro x y e
  simp only [Prod.mk.injEq] at e
  exact Tag.Block.ext e.1 e.2.1 e.2.2.1 e.2.2.2

theorem RingSeparates.block (I : Type) [Fintype I] [DecidableEq I] (h : RingSeparates R) :
    Separates (Tag.Block R I) := by
  intro D
  let E := D.biUnion (fun t => insert t.z (univ.image t.a ∪ univ.image t.b ∪
      univ.image (fun i : I × I => t.s.val i.1 i.2)))
  obtain ⟨S,gS,hS,π,hπ⟩ := h E
  have e {t : Tag.Block R I} (ht : t ∈ D) :
      (∀ i, t.a i ∈ E) ∧ (∀ i j, t.s.val i j ∈ E) ∧ (∀ i, t.b i ∈ E) ∧ t.z ∈ E := by
    refine ⟨fun i => mem_biUnion.mpr ⟨t,ht,mem_insert_of_mem (mem_union_left _
        (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))⟩,
      fun i j => mem_biUnion.mpr ⟨t,ht,mem_insert_of_mem (mem_union_right _
        (mem_image_of_mem (fun i : I × I => t.s.val i.1 i.2) (mem_univ (i,j))))⟩,
      fun i => mem_biUnion.mpr ⟨t,ht,mem_insert_of_mem (mem_union_left _
        (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))⟩,
      mem_biUnion.mpr ⟨t,ht,mem_insert_self _ _⟩⟩
  refine ⟨Tag.Block S I,inferInstance,block_finite S I,Tag.Block.changeRing π,?_⟩
  intro x hx y hy he
  obtain ⟨ax,sx,bx,zx⟩ := e hx
  obtain ⟨ay,sy,by',zy⟩ := e hy
  exact Tag.Block.ext
    (funext fun i => hπ (ax i) (ay i) (congrArg (fun t => t.a i) he))
    (Units.ext (Matrix.ext fun i j => hπ (sx i j) (sy i j)
      (congrArg (fun t => t.s.val i j) he)))
    (funext fun i => hπ (bx i) (by' i) (congrArg (fun t => t.b i) he))
    (hπ zx zy (congrArg Tag.Block.z he))

theorem integers : RingSeparates ℤ := by
  intro D
  have he : ∀ᶠ m : ℕ in atTop, ∀ x ∈ D, ∀ y ∈ D, (x : ZMod m) = y → x = y :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      Framing.Mark.distinguish x y
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℕ)).and he).exists
  letI : NeZero m := ⟨hm.ne'⟩
  exact ⟨ZMod m,inferInstance,inferInstance,Int.castRingHom (ZMod m),
    fun x hx y hy => h x hx y hy⟩

theorem gamma : Separates Draw.Gamma :=
  Separates.pull Matrix.SpecialLinearGroup.toGL
    (fun _ _ e => Subtype.ext (congrArg Units.val e)) (integers.matrix (Fin 3)).units

theorem chart (r : ℕ) : Separates (ChartGroup r) := by
  refine Separates.prod ?_ gamma
  intro D
  obtain ⟨Q,gQ,hQ,π,hπ⟩ := Framing.Mark.separate D
  exact ⟨Equiv.Perm Q,inferInstance,inferInstance,π,
    fun g hg k hk he => hπ g hg k hk (Classical.choice hQ) (congrArg (· (Classical.choice hQ)) he)⟩

open Generate
theorem tags (r : ℕ) (J : Type) [Fintype J] : Separates (T r J) :=
  Separates.power J (Separates.pull (Tag.J _ _).subtype Subtype.val_injective
    (((chart r).groupRing (ZMod 2)).block Three))

theorem body (r p : ℕ) [NeZero p] (J : Type) [Fintype J] : RingSeparates (Body r p J) :=
  ((tags r J).groupRing (ZMod p)).matrix Two

theorem outer (r p : ℕ) [NeZero p] (J : Type) [Fintype J] :
    Separates ↥(Tag.EL (Body r p J) Three) :=
  Separates.pull (Tag.EL _ _).subtype Subtype.val_injective ((body r p J).matrix Three).units

end LinearTest.Hon.FiniteImage
