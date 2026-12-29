import LinearTest.DrawPlan
import LinearTest.BitGame

/-! # Honest finite chart and the choice of an external origin (P §§2, G)
Every coset of the offset subgroup is given one origin. Right multiplication
by g^a adds a to this coordinate. Actual bit queries thus read from one
table at a common arbitrary internal point and arbitrary external base. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test BitGame ChartsRecovery Atom Equiv Words
open scoped Classical Matrix
variable {m r M k : ℕ} {O : Type}

def coset (h : GroupAt m) : Set (GroupAt m) := Set.range (fun a => h * offset a)

theorem coset_nonempty (h : GroupAt m) : (coset h).Nonempty :=
  ⟨_,Set.mem_range_self 0⟩

theorem coset_mul (h : GroupAt m) (a : Residue m) :
    coset (h * offset a) = coset h := by
  ext g
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨a+b,by dsimp only; rw [mul_assoc,offset_mul]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b-a,by dsimp only; rw [mul_assoc,offset_mul,show a + (b-a) = b by abel]⟩

def origin (h : GroupAt m) : GroupAt m := (coset_nonempty h).choose

theorem origin_mem (h : GroupAt m) : ∃ a, h * offset a = origin h :=
  (coset_nonempty h).choose_spec

def coordinate (h : GroupAt m) : Residue m := -(origin_mem h).choose

theorem coordinate_shift (h : GroupAt m) (a : Residue m) :
    coordinate (h * offset a) = coordinate h + a := by
  have he : origin (h * offset a) = origin h := by
    unfold origin
    congr 1
    exact coset_mul _ _
  have h1 := (origin_mem (h * offset a)).choose_spec.trans (he.trans (origin_mem h).choose_spec.symm)
  rw [mul_assoc,offset_mul] at h1
  have h2 := offset_injective (mul_left_cancel h1)
  unfold coordinate
  rw [← h2]
  abel

abbrev World (r m M : ℕ) := Chart.Point 3 r M × GroupAt m
abbrev Motion (r m : ℕ) := Chart.Block 3 r × GroupAt m

def action (r m M : ℕ) : Motion r m →* Perm (World r m M) where
  toFun g := {
    toFun x := (Chart.act x.1 g.1⁻¹,x.2 * g.2⁻¹)
    invFun x := (Chart.act x.1 g.1,x.2 * g.2)
    left_inv x := by simp [Chart.act_mul]
    right_inv x := by simp [Chart.act_mul] }
  map_one' := by ext x <;> simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    simp [Chart.act_mul,mul_assoc]

def motion (r m : ℕ) : Label (Ground r) m → Motion r m :=
  Sum.elim (fun i => (ground r i,1)) (fun h => (1,h))

theorem motion_word (z : Fin r → ℤ) (a : Residue m) :
    word (orient (motion r m)) (rename Sum.inl (translate z) ++ offsetWord a) =
      (Chart.translation 3 z,offset a) := by
  rw [MarkerWord.append,rename_eval]
  have hi : word (orient (fun i => motion r m (Sum.inl i))) (translate z) =
      (Chart.translation 3 z,1) := by
    refine (word_hom (MonoidHom.inl (Chart.Block 3 r) (GroupAt m)) (ground r) (translate z)).trans ?_
    rw [eval_translate]
    rfl
  have he : word (orient (motion r m)) (offsetWord a) = (1,offset a) := by
    by_cases h : a = 0
    · subst a
      rw [offsetWord,if_pos rfl,word,show offset (0:Residue m) = 1 from shear_zero _]
      rfl
    · rw [offsetWord,if_neg h,word,word,mul_one]
      rfl
  rw [hi,he]
  simp

namespace Plan
variable (P : Plan r k O) (V : O → Shape r) (M : ℕ)

def HonestTable := ∀ j : P.J, Residue P.m →
  (Fin (V (P.ty (j,0))).width → ZMod M) → Bool

def paint (f : P.HonestTable V M) (j : P.J) (x : World r P.m M) : Bool :=
  Chart.color (V (P.ty (j,0))).v (f j (coordinate x.2)) x.1

def tuple (f : P.HonestTable V M) (a : Parameters P.m P.t) (s : Residue P.m)
    (x : Fin r → ZMod M) : Bits k :=
  fun i => f (P.key a i) (s + P.addressAt a i)
    ((x + Chart.red M (P.step a i)) ᵥ* Chart.redMat M (V (P.ty (P.key a i,0))).v)

theorem tuple_read (f : P.HonestTable V M) (a : Parameters P.m P.t)
    (x : World r P.m M) :
    bitsAt (action r P.m M) (P.paint V M f) (motion r P.m) (P.probe a).native.u x =
      P.tuple V M f a (coordinate x.2) x.1.2 := by
  funext i
  dsimp only [bitsAt,probe,query,access,BitGame.ExternalPorts.via,ports,tuple,addressAt]
  rw [motion_word]
  have act_inv (x : World r P.m M) (g : Motion r P.m) : (action r P.m M g)⁻¹ x =
      (Chart.act x.1 g.1,x.2 * g.2) := rfl
  rw [map_inv,act_inv,paint]
  dsimp only
  rw [coordinate_shift,Chart.offset]

end Plan
end LinearTest.Draw
