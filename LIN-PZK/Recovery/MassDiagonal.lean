import Recovery.MassPairRepair

/-!
# No padding is needed for the diagonal product in P p. 16

Every group acting freely on the auxiliary quotient has order dividing
the size of that quotient. The same fact for the base action supplies
the other factor. Each pair action can therefore be completed on the
same original product, without any extra orbits.
-/
noncomputable section
namespace LinearTest.PanelRepair
open scoped Classical

namespace Free
variable {A H K X Q : Type} [Group A] [Group H] [Group K]

/-- The auxiliary regular action induced by a subgroup embedding. -/
def quotientAction [Group Q] (ι : H →* Q) (h : Function.Injective ι) : Free H Q where
  act u z := ι u * z
  one z := by simp
  mul u v z := by rw [map_mul,mul_assoc]
  inj _ := fun _ _ he => h (mul_right_cancel he)

/-- Restrict the repaired pair action to an incident panel group. -/
def panel (P : Free (A × H) X) (ι : K →* H) (hi : Function.Injective ι) :
    Free (A × K) X where
  act u x := P.act (u.1,ι u.2) x
  one x := by simp [P.one]
  mul u v x := by
    change P.act (u.1*v.1,ι (u.2*v.2)) x = _
    rw [map_mul,← P.mul]
    rfl
  inj x := by
    intro a b he
    have hh : (a.1,ι a.2) = (b.1,ι b.2) := P.inj x he
    exact Prod.ext (Prod.mk.inj hh).1 (hi (Prod.mk.inj hh).2)

def base (P : Free A X) (Q : Type) : Free A (X × Q) where
  act a x := (P.act a x.1,x.2)
  one x := by simp [P.one]
  mul a b x := by simp only [P.mul]
  inj x := fun _ _ h => P.inj x.1 (congrArg Prod.fst h)

end Free

namespace Table
variable {A H X Q : Type} [Group A] [Group H] (P : Free A X) (D : Free H Q)
    (U : H → Equiv.Perm X)

def diagonal (h : H) := Equiv.prodCongr (U h) (D.perm h)

theorem diagonal_valid {x : X} (hx : valid (fun h => U h) x) (z : Q) :
    valid (fun h => diagonal D U h) (x,z) := by
  intro h k
  exact Prod.ext (hx h k) (D.mul h k z).symm

theorem diagonal_repair [Fintype A] [Fintype H] [Fintype X] [Fintype Q]
    (hc : ∀ a h x, U h (P.act a x) = P.act a (U h x)) :
    ∃ R : Free (A × H) (X × Q),
      (∀ a x, R.act (a,1) x = (P.act a x.1,x.2)) ∧
      ∀ x, valid (fun h => U h) x → ∀ z h, R.act (1,h) (x,z) = diagonal D U h (x,z) := by
  have hd : Fintype.card (A × H) ∣ Fintype.card (X × Q) := by
    rw [Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_dvd_mul P.divides D.divides
  have hcomm (a : A) (h : H) (y : X × Q) :
      diagonal D U h ((P.base Q).act a y) = (P.base Q).act a (diagonal D U h y) :=
    Prod.ext (hc a h y.1) rfl
  obtain ⟨R,hR,he⟩ := repair_pair (P.base Q) (fun h => diagonal D U h) hd
    (diagonal D U 1).injective hcomm Set.univ Prod.snd D.act D.inj (fun _ _ _ _ => rfl)
  exact ⟨R,hR,fun x hx z => he _ (Set.mem_univ _) (diagonal_valid D U hx z)⟩

end Table
end LinearTest.PanelRepair
