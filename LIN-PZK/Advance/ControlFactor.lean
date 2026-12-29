import Advance.ControlModels

/-! Splitting a fixed control word into its external matrix and its
native chart subword. This is a group identity in any realization
where the external and native chart actions commute. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 160000
namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv Expand Decomp
open scoped Classical Topology

variable {r : ℕ} {G : Type} [Group G]

def groundOnly : W (Controls r) → W (Controls r)
  | [] => []
  | (.inl x,b) :: w => (.inl x,b) :: groundOnly w
  | (.inr _,_) :: w => groundOnly w

def extLetter : Controls r → Gamma := Sum.elim (fun _ => 1) Subtype.val

def externalPart (w : W (Controls r)) : Gamma := word (orient extLetter) w

theorem externalPart_motion (w : W (Controls r)) :
    externalPart w = (word (orient motion) w).2 := by
  let π : ChartGroup r →* Gamma := MonoidHom.snd _ _
  have h : extLetter (r:=r) = fun x => π (motion x) := by funext x; cases x <;> rfl
  rw [externalPart,h,word_hom]
  rfl

theorem split_controls (u : Controls r → G) (v : Gamma →* G)
    (hr : ∀ a, u (.inr a) = v a.val)
    (hc : ∀ x g, Commute (v g) (u (.inl x))) (w : W (Controls r)) :
    word (orient u) w = v (externalPart w) * word (orient u) (groundOnly w) := by
  unfold externalPart
  induction w with
  | nil => simp only [word,groundOnly,map_one,one_mul]
  | cons z w ih =>
    rcases z with ⟨x,b⟩
    cases x with
    | inl x =>
      have h : extLetter (r:=r) (.inl x) = (1:Gamma) := rfl
      have hs : orient (extLetter (r:=r)) (Sum.inl x,b) = (1:Gamma) := by
        cases b <;> simp [orient,h]
      have ht : Commute (v (word (orient extLetter) w)) (orient u (.inl x,b)) := by
        cases b
        · exact (hc x _).inv_right
        · exact hc x _
      rw [word,ih,word,hs,one_mul,groundOnly,word,← mul_assoc,← ht.eq,mul_assoc]
    | inr a =>
      have hs : orient u (Sum.inr a,b) = v (orient (extLetter (r:=r)) (Sum.inr a,b)) := by
        have ha : extLetter (r:=r) (.inr a) = a.val := rfl
        cases b <;> simp [orient,ha,hr]
      rw [word,ih,hs,word,map_mul,mul_assoc,groundOnly]

theorem groundOnly_external (w : W AnchorSet) :
    groundOnly (r:=r) (rename Sum.inr w) = [] := by
  induction w with
  | nil => rfl
  | cons z w ih => exact ih

theorem externalPart_external (w : W AnchorSet) :
    externalPart (r:=r) (rename Sum.inr w) = word (orient Subtype.val) w := by
  rw [externalPart,rename_eval]
  rfl

end LinearTest.Hon.Generate
