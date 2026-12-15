import RibbonFive

/-!
# The 26-step test applies at every actual short-gap entry

The excluded 14-history would already have hit the fresh column
three steps earlier. Its absence is essential: merely assuming an
arbitrary continuation from an isolated fresh-entry state would
not justify rejecting that history.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Entry
variable {s : State} {t n m : Nat} {a b : Int}

theorem table_two : table 2=[] := by decide +kernel

theorem table_six : table 6=[(quick,1)] := by decide +kernel

theorem short_range (h : Gap s n) (hs : n=6 ∨ n=10 ∨ n=14)
    (hv : n=14 → reads s n≠excluded) :
    audit (reads s n)=true ∧ -3≤(run s n).pos.2 ∧ (run s n).pos.2≤1 := by
  rcases hs with rfl|rfl|rfl
  · have hh := h.mem
    rw [table_six,List.mem_singleton,Prod.mk.injEq] at hh
    rw [hh.1,hh.2]
    exact ⟨quick_ok,by decide⟩
  · rw [h.ten.1,h.ten.2]
    exact ⟨ten_ok,by decide⟩
  have hh := h.fourteen
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with ⟨hx,hy⟩|⟨hx,_⟩|⟨hx,hy⟩|⟨hx,hy⟩
  · rw [hx,hy]
    exact ⟨common_ok,by decide⟩
  · exact (hv rfl hx).elim
  · rw [hx,hy]
    exact ⟨low_ok,by decide⟩
  rw [hx,hy]
  exact ⟨rival_ok,by decide⟩

theorem no_excluded (h : Pair s a b t 14) (hs : Supported s a b)
    (ht : 4≤t) (he : eastEnd s b t<(run s (t+1)).pos.1) :
    reads (center (run s (t+1))) 14≠excluded := by
  let r := t-4
  let v := (-(run s (t+1)).pos.1,-(run s (t+1)).pos.2)
  let u := translate v (run s r)
  have hu : run u 5=center (run s (t+1)) := by
    rw [show u=translate v (run s r) from rfl,translate_run,←run_add,
      show r+5=t+1 by unfold r;omega]
    rfl
  have hg : Gap (run u 5) 14 := by rw [hu];exact h.normal hs he
  have hpast : (run u 2).pos.1<0 := by
    have hx := (head s a b (r+2)).2
    have hy := (edges_mono s a b (i:=r+2) (j:=t) (by unfold r;omega)).2
    rw [show u=translate v (run s r) from rfl,translate_run,←run_add]
    change -(run s (t+1)).pos.1+(run s (r+2)).pos.1<0
    omega
  rw [←hu]
  exact hg.excluded_impossible hpast

theorem around (hx : s.pos.1=1) (hy : -3≤s.pos.2 ∧ s.pos.2≤1)
    (hm : m≤26) : grid (run s m).pos := by
  have h₁ := travel .east s m
  have h₂ := travel .north s m
  simp only [Reach,along,stride] at h₁ h₂
  unfold grid
  split at h₁ <;> split at h₂ <;> omega

theorem short_check (h : Gap s n) (hs : n=6 ∨ n=10 ∨ n=14)
    (hv : n=14 → reads s n≠excluded) :
    (∀ m≤26, (∀ i<m, (run (run s n) i).pos.1≤1) →
      1<(run (run s n) m).pos.1 → m=10) ∧
    reads (run s n) 20≠uniqueTen++uniqueTen := by
  obtain ⟨hu,hy⟩ := short_range h hs hv
  rw [audit,Bool.and_eq_true,Bool.not_eq_true'] at hu
  have hr := h.follows
  constructor
  · intro m hm hl hn
    have ha := hu.1
    rw [hr.1,hr.2.1] at ha
    have := seek_sound (init_fits hr.2.2)
      (fun _ hi => around h.finish hy (Nat.le_trans hi hm)) ha hm hl hn
    omega
  intro he
  have hh := reads_compatible hr 20
  rw [he,hu.2] at hh
  contradiction

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.table_two
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.table_six
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.short_range
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.no_excluded
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.around
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.short_check
