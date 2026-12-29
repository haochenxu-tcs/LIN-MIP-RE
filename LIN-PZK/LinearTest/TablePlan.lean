import LinearTest.DrawPlan
import LinearTest.TableBinary
import LinearTest.TableOffset

/-! # One uniform binary sampler for finite arithmetic windows
All 101 bits at each name, site and shift are addressed, even when a
particular test ignores some of them. One shared decoder is used on all
cells, including bit strings outside the image of the encoder. -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset Run
open scoped Classical BigOperators

abbrev Spot := Option (Fin 5)
abbrev PlanCell (J U : Type) := J × Spot × U
abbrev wireCount (J U : Type) [Fintype J] [Fintype U] := Fintype.card (PlanCell J U) * 101
abbrev Observations (J U : Type) := J → Spot → U → Bin

def position (J U : Type) [Fintype J] [Fintype U] :
    (PlanCell J U × Fin 101) ≃ Fin (wireCount J U) :=
  (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)).trans finProdFinEquiv

def readWindow {J U : Type} [Fintype J] [Fintype U]
    (z : Parity.Bits (wireCount J U)) : Observations J U :=
  fun j s u => dec (fun b => z (position J U ((j,s,u),b)))

def addressPair {m : ℕ} (z : Draw.Parameters m 0) : Run.Pair (2^m) :=
  (Draw.address m z.1,Draw.address m z.2.1)

theorem addressPair_mean {m : ℕ} (f : Run.Pair (2^m) → ℝ) :
    (𝔼 z : Draw.Parameters m 0, f (addressPair z)) = 𝔼 p, f p := by
  let e := Equiv.prodCongr (Draw.address m) (Draw.address m)
  refine Eq.trans ?_ (Fintype.expect_equiv e (fun a => f (e a)) f (fun _ => rfl))
  rw [mean_pair,mean_pair]
  simp only [mean_pair,addressPair,e,Equiv.prodCongr_apply,Prod.map_apply,Fintype.expect_const]

variable {I J U : Type} [Fintype J] [Fintype U] (D : I → Shape 8)
  (ty : J → I) (shift : U → Fin 8 → ℤ) {m : ℕ} (hm : 0 < m)
  (E : Draw.Residue m) (check : Run.Pair (2^m) → Observations J U → Bool)

def program : Draw.Plan 8 (wireCount J U) I where
  m := m
  t := 0
  E := E
  pos := hm
  J := J × Fin 101
  H := Unit
  ty a := ty a.1.1
  step _ i := shift ((position J U).symm i).1.2.2
  site _ i := ((position J U).symm i).1.2.1
  key _ i := (((position J U).symm i).1.1,((position J U).symm i).2)
  accept a z := check (addressPair a) (readWindow z)

theorem program_fixed : (program ty shift hm E check).Fixed (univ.image shift) :=
  fun _ _ => mem_image_of_mem _ (mem_univ _)

theorem program_address (a : Draw.Parameters m 0) (i : Fin (wireCount J U)) :
    (program ty shift hm E check).addressAt a i =
      sites E (addressPair a) ((position J U).symm i).1.2.1 := by
  unfold Draw.Plan.addressAt
  rw [← sites_siteAt]
  simp only [Draw.tape,Equiv.apply_symm_apply]
  rfl

abbrev Bins (D : I → Shape 8) (ty : J → I) (m M : ℕ) :=
  ∀ j : J, Draw.Residue m → (Fin (D (ty j)).width → ZMod M) → Bin

variable {M : ℕ}

def decodeProgram (f : Tape.Tables D (program ty shift hm E check).target M) : Bins D ty m M :=
  fun j a x => dec fun b => f ((j,b),a) x

def encodeProgram (g : Bins D ty m M) : Tape.Tables D (program ty shift hm E check).target M :=
  fun j x => enc (g j.1.1 j.2 x) j.1.2

theorem decode_encode_program (g : Bins D ty m M) :
    decodeProgram D ty shift hm E check (encodeProgram D ty shift hm E check g) = g := by
  funext j a x
  exact enc_dec (g j a x)

def windowAt (g : Bins D ty m M) (a : Run.Pair (2^m)) (x : Fin 8 → ZMod M) :
    Observations J U :=
  fun j s u => g j (sites E a s) (reduced M (D (ty j)).v (x + red M (shift u)))

theorem window_observe (f : Tape.Tables D (program ty shift hm E check).target M)
    (a : Draw.Parameters m 0) (x : Fin 8 → ZMod M) :
    let P := program ty shift hm E check
    readWindow (J := J) (U := U) (fun i =>
      f (P.key a i,P.addressAt a i)
        (reduced M (D (ty (P.key a i).1)).v (x + red M (P.step a i)))) =
    windowAt D ty shift E (decodeProgram D ty shift hm E check f) (addressPair a) x := by
  dsimp only
  funext j s u
  dsimp only [readWindow,windowAt,decodeProgram]
  apply congrArg dec
  funext b
  rw [program_address]
  dsimp only [program]
  rw [Equiv.symm_apply_apply]

variable [NeZero M]

theorem program_decode (f : Tape.Tables D (program ty shift hm E check).target M) :
    joint D (program ty shift hm E check).target M f =
      Run.rate (fun p : Run.Pair (2^m) × (Fin 8 → ZMod M) =>
        check p.1 (windowAt D ty shift E (decodeProgram D ty shift hm E check f) p.1 p.2)) := by
  rw [Run.rate,mean_pair]
  refine Eq.trans ?_ (addressPair_mean (m := m) _)
  apply expect_congr rfl
  intro a _
  rw [rate_expect]
  apply expect_congr rfl
  intro x _
  exact congrArg (fun q => Probe.bad (check (addressPair a) q = true))
    (window_observe D ty shift hm E check f a x)

theorem program_law (f : Tape.Tables D (program ty shift hm E check).target M) :
    ∃ g : ∀ j : J, Draw.Residue m → (Fin (D (ty j)).width → ZMod M) → Bin,
    joint D (program ty shift hm E check).target M f =
      Run.rate (fun p : Run.Pair (2^m) × (Fin 8 → ZMod M) =>
        check p.1 (fun j s u =>
          g j (sites E p.1 s) (reduced M (D (ty j)).v (p.2 + red M (shift u))))) :=
  ⟨_,program_decode D ty shift hm E check f⟩

theorem program_pack (g : Bins D ty m M) :
    ∃ f : Tape.Tables D (program ty shift hm E check).target M,
    joint D (program ty shift hm E check).target M f =
      Run.rate (fun p : Run.Pair (2^m) × (Fin 8 → ZMod M) =>
        check p.1 (fun j s u =>
          g j (sites E p.1 s) (reduced M (D (ty j)).v (p.2 + red M (shift u))))) := by
  refine ⟨encodeProgram D ty shift hm E check g,?_⟩
  rw [program_decode,decode_encode_program]
  rfl

end LinearTest.Table8
