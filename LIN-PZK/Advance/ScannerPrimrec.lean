import Advance.ScannerSnapshot

/-! All five finite strings and both flags of a row are primitive recursive
jointly in the input word and the number holding the random bits. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1400000
namespace LinearTest.Time.Clock
open Parity Names Encode Structural Primrec
open scoped Classical
variable {t k b L p : ℕ} {I : Type} [Fact p.Prime]
    (q : Device p t k L b I) (e : List Bool → ℕ) (he : Primrec e)

include he

theorem queryAt_pr (j : Fin 4) {Z : Type} [Primcodable Z]
    (u : OutCol p t k L b I → Z) :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      List.ofFn (fun i => u (query p q (digits (e x))
        (random _ t k (slots p) b (fun v => Flat.bits r v.val)) j i))) := by
  refine Primrec₂.mk (((table_pr p (ask p q j) e he u).comp fst snd).of_eq ?_)
  intro a
  simp only [communicate_eq,query]

theorem front_pr (u : OutCol p t k L b I → Bool) :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      u (query p q (digits (e x))
        (random _ t k (slots p) b (fun v => Flat.bits r v.val)) 0 0)) := by
  refine Primrec₂.mk (((list_getD false).comp
    ((queryAt_pr q e he 0 u).comp fst snd) (const 0)).of_eq ?_)
  intro a
  simp [List.getD,List.ofFn_succ]

theorem snapshot_row_pr :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      encodeBus (snapshot q (digits (e x)) (Nat.succ_pos _) (fun i => Flat.bits r i.val)).1) :=
  queryAt_pr q e he 0 (fun a => symCode a.1)

theorem snapshot_single_pr :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      (snapshot q (digits (e x)) (Nat.succ_pos _) (fun i => Flat.bits r i.val)).2.1) :=
  front_pr q e he (fun a => a.2.2.1)

theorem snapshot_rhs_pr :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      (snapshot q (digits (e x)) (Nat.succ_pos _) (fun i => Flat.bits r i.val)).2.2.1) :=
  front_pr q e he (fun a => a.2.2.2.1)

variable [Fintype I]

theorem snapshot_col_pr (j : Fin 4) :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      encodeBus ((snapshot q (digits (e x)) (Nat.succ_pos _) (fun i => Flat.bits r i.val)).2.2.2 j)) :=
  queryAt_pr q e he j (fun a => symCode a.2.1)

theorem snapshot_pr :
    Primrec₂ (fun x : List Bool => fun r : ℕ =>
      encodeSnapshot (snapshot q (digits (e x)) (Nat.succ_pos _) (fun i => Flat.bits r i.val))) :=
  Primrec₂.mk (((snapshot_row_pr q e he).comp fst snd).pair
    (((snapshot_single_pr q e he).comp fst snd).pair
      (((snapshot_rhs_pr q e he).comp fst snd).pair
        ((query_pr p q e he (fun a => symCode a.2.1)).comp fst snd))))

end LinearTest.Time.Clock
