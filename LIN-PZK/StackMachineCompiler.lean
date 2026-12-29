import PhysicalBank
import PhysicalDriver

/-!
# Compilation with two independent input prefixes

The budget chosen at the end must suffice for all banks, including
printing the output. The bound used to choose it holds uniformly for
every physical tape at least as long as the prescribed prefixes.
-/

noncomputable section
namespace Bridge
open Fast
open LinearTest.PolyStack (Input Machine budget)
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace Driver

variable (H : Type) [Finite H]

/-- The first three positions belong to the external arguments. Position
three receives the output, and the remaining stacks are private. -/
def address : Option (Fin 3) ⊕ H → Fin (Nat.card H + 1 + 3)
  | .inl none => ⟨3,by omega⟩
  | .inl (some i) => ⟨i.val,by omega⟩
  | .inr j => ⟨4 + (Finite.equivFin H j).val, by
      have := (Finite.equivFin H j).isLt
      omega⟩

def layout : Option (Fin 3) ⊕ H ↪ Fin (Nat.card H + 1 + 3) where
  toFun := address H
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    rcases i with (_|i)|i <;> rcases j with (_|j)|j <;>
      simp only [address] at he <;> first | rfl | omega | skip
    · exact congrArg (fun k => Sum.inl (some k)) (Fin.ext he)
    · exact congrArg Sum.inr ((Finite.equivFin H).injective (Fin.ext (Nat.add_left_cancel he)))

variable {H} (P : Core (Option (Fin 3) ⊕ H))

def actual : Machine :=
  machine (P.rename (layout H)) (layout H (.inl none))

theorem loading (u : Input) (m : ℕ) (i : Option (Fin 3) ⊕ H) :
    (actual P).load m u (layout H i) =
      Sum.elim (put [] (initial u m)) (empty H) i := by
  rcases i with (_|i)|i
  · rfl
  · fin_cases i <;> rfl
  · simp only [Machine.load,layout,Function.Embedding.coeFn_mk,address,
      Sum.elim_inr,empty]
    split_ifs <;> first | rfl | omega

theorem produce {u : Input} {m n : ℕ} {z : Word}
    (h : P.Runs n (Sum.elim (put [] (initial u m)) (empty H))
      (Sum.elim (put z (initial u m)) (empty H))) (hb : n + z.length ≤ m) :
    (actual P).output ((actual P).execute m u) = z.map Bool.toNat := by
  let t := Sum.elim (put z (initial u m)) (empty H)
  let w := Core.frame (layout H) t ((actual P).load m u)
  have ht : (P.rename (layout H)).Runs n ((actual P).load m u) w :=
    h.rename (layout H) (loading P u m) (Core.frame_hit _ _ _)
      (fun _ hi => Core.frame_miss _ _ _ hi)
  have hw : w (layout H (.inl none)) = z := Core.frame_hit _ _ _ _
  have hc := correct (P.rename (layout H)) (layout H (.inl none)) (n := m) (x := u)
    ht (by rw [hw]; exact hb)
  rw [hw] at hc
  exact hc

end Driver

open Driver

theorem stack {C D : ℕ} {f : PZK.Word → ℕ → ℕ → Word}
    (h : W (inputs C D) (fun x => f x.1 x.2.1 x.2.2)) :
    LinearTest.PolyStack.Computes (fun x r j => (f x r j).map Bool.toNat) := by
  let g := fun u : Input => f u.1 u.2.1 u.2.2
  have impl := prepare C D (f := g) h
  have len := impl.small
  obtain ⟨H,hH,P,n,hn,hp⟩ := impl
  letI : Finite H := hH
  obtain ⟨a,b,hb⟩ := (hn.add len).add (smallWidth C D)
  refine ⟨actual P,a,b,?_⟩
  intro x r j
  let u : Input := (x,r,j)
  let m := budget a b x
  have hm : budget C D x ≤ m := by
    let y : (expanded C D).X := ⟨(u,budget C D x),le_rfl⟩
    exact (Nat.le_add_left _ _).trans (hb y)
  let y : (expanded C D).X := ⟨(u,m),hm⟩
  have bound : n y + (g u).length ≤ m := (Nat.le_add_right _ _).trans (hb y)
  exact produce P (u := u) (m := m) (z := g u) (hp y) bound

end Bridge
