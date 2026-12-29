import InputMarginal

/-!
## Computing the address lists

The local branch reads the certificate address directly. Increment uses
the low digit of the list index. For addition the first and sum ports
are both uniform, even for a highly concentrated second summand. The
second port keeps every multiplicity of its symbol digit.
-/

noncomputable section
namespace PZK.Input.Index
open LinearTest LinearTest.ChartsRecovery LinearTest.Table8 Finset
open scoped BigOperators Classical
set_option maxHeartbeats 250000
set_option Elab.async false
set_option synthInstance.maxSize 8192

/-- A fixed lookup on the twenty distinguished certificate ports. -/
def tokenPort (t : template.Token) : Option Port :=
  (List.ofFn (finSuccEquiv 19)).find? (fun u => decide (tag u = t))

variable (w : Instance)

def tokenAddress (j : Pos w) (t : template.Token) : Name w :=
  match tokenPort t with
  | some u => signal w (port w j u)
  | none => (.inr t,place w j)

theorem tokenAddress_eq (j : Pos w) (t : template.Token) :
    tokenAddress w j t = address w j t := by
  unfold tokenAddress
  cases h : tokenPort t with
  | some u =>
    have e : tag u = t := of_decide_eq_true (List.find?_some (p:=fun v => decide (tag v = t)) (a:=u) (l:=List.ofFn (finSuccEquiv 19)) h)
    exact (e ▸ address_tag w j u).symm
  | none =>
    have hn : ¬ ∃ u, tag u = t := by
      rintro ⟨u,hu⟩
      have hm : u ∈ List.ofFn (finSuccEquiv 19) :=
        List.mem_ofFn.mpr ((finSuccEquiv 19).surjective u)
      exact (List.find?_eq_none.mp h u hm) (decide_eq_true hu)
    rw [address,dif_neg hn]

def addList (c : Pos w → Digit w) (a : Fin 4) (x : Pos w) : Name w :=
  let d := dig w (AddressDigits.digit x 0)
  ![d,dig w (c x),d,constant w 2] a

private theorem addList_law_aux {L : ℕ} [NeZero L] {A : Type}
    (d : ZMod L → A) (B : A) (c : AddressDigits.Position L → ZMod L)
    (a : Fin 4) (f : A → ℝ) :
    (𝔼 p : AddressDigits.Position L × ZMod L, f (CarryQueries.addOp d B c p a)) =
      𝔼 j, f (![d (AddressDigits.digit j 0),d (c j),d (AddressDigits.digit j 0),B] a) := by
  fin_cases a
  · change (𝔼 p : AddressDigits.Position L × ZMod L, f (d p.2)) = _
    rw [Run.mean_pair]
    simp only [Fintype.expect_const]
    exact (AddressDigits.uniform 0 (fun t => f (d t))).symm
  · change (𝔼 p : AddressDigits.Position L × ZMod L, f (d (c p.1))) = _
    rw [Run.mean_pair]
    simp only [Fintype.expect_const]
    rfl
  · change (𝔼 p : AddressDigits.Position L × ZMod L, f (d (p.2 + c p.1))) = _
    rw [Run.mean_pair]
    exact (AddressDigits.sum_uniform c (fun t => f (d t))).trans
      (AddressDigits.uniform 0 (fun t => f (d t))).symm
  · change (𝔼 _p : AddressDigits.Position L × ZMod L, f B) = 𝔼 _j : AddressDigits.Position L, f B
    simp only [Fintype.expect_const]

theorem addList_law (c : Pos w → Digit w) (a : Fin 4) (f : Name w → ℝ) :
    (𝔼 p : Pos w × Digit w, f (CarryQueries.addOp (dig w) (constant w 2) c p a)) =
      𝔼 j, f (addList w c a j) :=
  addList_law_aux _ _ _ _ _

private theorem eq_four {A B : Type} (g : A → B) (x y : Fin 4 → A)
    (h0 : g (x 0) = g (y 0)) (h1 : g (x 1) = g (y 1))
    (h2 : g (x 2) = g (y 2)) (h3 : g (x 3) = g (y 3))
    (a : Fin 4) : g (x a) = g (y a) := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem addList_key (c : Pos w → Digit w) (a : Fin 4) (x y : Pos w) :
    (addList w c a x).1 = (addList w c a y).1 :=
  eq_four Prod.fst (fun i => addList w c i x) (fun i => addList w c i y)
    (Eq.refl (Sum.inl 3)) (Eq.refl (Sum.inl 3)) (Eq.refl (Sum.inl 3))
    (Eq.refl (constant w 2).1) a

/-- One entry of the length-N marginal list at a given query port. -/
def explicitName : ∀ i : Kind16, Fin (arity i) → Pos w → Name w
  | none, a, x => tokenAddress w x (template.queryIndex.symm a).1
  | some none, a, x => CarryQueries.incOp (dig w) (constant w 0) (constant w 2)
      (AddressDigits.digit x 0) a
  | some (some none), a, x => addList w (fun j => AddressDigits.digit j 0) a x
  | some (some (some b)), a, x => addList w (fun j => letter w.E j (out b)) a x

theorem explicit_key (i : Kind16) (a : Fin (arity i)) (x y : Pos w) :
    (explicitName w i a x).1 = (explicitName w i a y).1 := by
  rcases i with _|(_|(_|b))
  · simp only [explicitName,tokenAddress_eq]
    exact query_key w none a x y
  · exact query_key w (some none) a (AddressDigits.digit x 0) (AddressDigits.digit y 0)
  · exact addList_key w (fun j => AddressDigits.digit j 0) a x y
  · exact addList_key w (fun j => letter w.E j (out b)) a x y

theorem explicit_law (i : Kind16) (a : Fin (arity i)) (f : Name w → ℝ) :
    (𝔼 x, f (sampledName w i a x)) = 𝔼 t, f (explicitName w i a t) := by
  rcases i with _|(_|(_|b))
  · simp only [explicitName,tokenAddress_eq]
    exact parameter_law w none (fun j => f (queryName w none a j))
  · exact (parameter_law w (some none) (fun d => f (queryName w (some none) a d))).trans
      (AddressDigits.uniform 0 (fun d => f (queryName w (some none) a d))).symm
  · exact addList_law w (fun j => AddressDigits.digit j 0) a f
  · exact addList_law w (fun j => letter w.E j (out b)) a f

theorem explicit_marginal (i : Kind16) (a : Fin (arity i)) (f : Name w → ℝ) :
    (𝔼 x, f (sampledName w i a x)) =
      𝔼 t, f ((explicitName w i a 0).1, (explicitName w i a t).2) := by
  rw [explicit_law]
  apply expect_congr rfl
  intro t _
  exact congrArg f (Prod.ext (explicit_key w i a t 0) rfl)

end PZK.Input.Index
