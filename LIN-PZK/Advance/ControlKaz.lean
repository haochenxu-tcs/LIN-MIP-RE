import Advance.ControlStab

/-! A finite list of true relations forcing property (T) of the
observed images of the native group and the stabilizer alphabets.
No finite presentation of the integral special linear group is used. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 260000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom OuterKit
open scoped Classical
variable {r : ℕ} {G : Type} [Group G]
def Satisfies (u : Controls r → G) (L : ChartList r) : Prop :=
  ∀ a ∈ L, word (orient u) a.val = 1

theorem Satisfies.mono {u : Controls r → G} {L L' : ChartList r}
    (h : Satisfies u L) (he : L' ⊆ L) : Satisfies u L' := fun _ hx => h _ (he hx)

section
variable {A I : Type} [Group A] [Fintype I]
    (b : I → A) (hb : Subgroup.closure (Set.range b) = ⊤)
    (ht : RelativeT.Property A ⊤) (ι : A →* ChartGroup r) (f : W I → W (Controls r))
    (hf : ∀ w, word (orient motion) (f w) = ι (word (orient b) w))

def packet (hb : Subgroup.closure (Set.range b) = ⊤)
    (ht : RelativeT.Property A ⊤) (ι : A →* ChartGroup r) (f : W I → W (Controls r))
    (hf : ∀ w, word (orient motion) (f w) = ι (word (orient b) w)) : ChartList r :=
  let t := Kazhdan.Cover.finite_relations b hb ht
  Finset.univ.image (fun x : ↥t.choose => ⟨f (syntaxOf x.val),by
    rw [hf,syntax_eval,t.choose_spec.1 _ x.property,map_one]⟩)

theorem packet_property (u : Controls r → G) (v : I → G)
    (hv : ∀ w, word (orient u) (f w) = word (orient v) w)
    (h : Satisfies u (packet b hb ht ι f hf)) :
    RelativeT.Property (FreeGroup.lift v).range ⊤ := by
  let t := Kazhdan.Cover.finite_relations b hb ht
  let R := (t.choose : Set (FreeGroup I))
  have hr (x) (hx : x ∈ R) : FreeGroup.lift v x = 1 := by
    have hs : ∃ a ∈ packet b hb ht ι f hf, a.val = f (syntaxOf x) :=
      ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x,hx⟩ : ↥t.choose)),rfl⟩
    obtain ⟨a,ha,he⟩ := hs
    have hq := h _ ha
    rwa [he,hv,syntax_eval] at hq
  let q : PresentedGroup R →* G := PresentedGroup.toGroup hr
  have he : (FreeGroup.lift v).range = q.range := by
    rw [← range_generated _ _ (FreeGroup.closure_range_of _),
      ← range_generated q _ (PresentedGroup.closure_range_of _)]
    simp only [FreeGroup.lift.of,q,PresentedGroup.toGroup.of]
  rw [he]
  exact Levi.quotient_property t.choose_spec.2 q.rangeRestrict q.rangeRestrict_surjective

end

def nativeList (r : ℕ) : ChartList r :=
  packet (ground r) (Levi.chartThree r) (Levi.chart (by decide) Kazhdan.sl3_property r)
    (groundIncl r) (rename Sum.inl) (by
      intro w
      rw [rename_eval]
      exact word_hom (groundIncl r) (ground r) w)

def guardList (s : Shape r) : ChartList r :=
  packet (fixedGenerators s) (Levi.stabilizerThree s.v s.w s.split)
    (Levi.chart_stabilizer (by decide) Kazhdan.sl3_property s.v s.w s.split)
    (fixedIncl s) (guardPath s) (guardPath_honest s)

def nativeMark (u : Controls r → G) (x : Ground r) := u (.inl x)
def guardMark (u : Controls r → G) (s : Shape r) (x : Ground r) :=
  (word (orient u) (rename Sum.inl (guardWord s x)))⁻¹

def nativeImage (u : Controls r → G) := (FreeGroup.lift (nativeMark u)).range
def guardImage (u : Controls r → G) (s : Shape r) := (FreeGroup.lift (guardMark u s)).range

theorem native_property (u : Controls r → G) (h : Satisfies u (nativeList r)) :
    RelativeT.Property (nativeImage u) ⊤ := by
  unfold nativeList at h
  exact packet_property _ _ _ _ _ _ u (nativeMark u) (fun w => rename_eval _ _ w) h

theorem guard_property (u : Controls r → G) (s : Shape r) (h : Satisfies u (guardList s)) :
    RelativeT.Property (guardImage u s) ⊤ := by
  unfold guardList at h
  exact packet_property _ _ _ _ _ _ u (guardMark u s) (guardPath_eval s u) h

end LinearTest.Hon.Generate.Center
