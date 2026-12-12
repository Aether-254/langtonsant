import TenRoster
import TenClassification
import TenWay

/-!
From an accepted row certificate to a seed hit, then to classification.
The proof rules out infinitely many unresolved local moves by one-end
escape, not by assuming a bounded number of launches.
-/
namespace LangtonsAnt.WidthTen
open DiagonalStrip

theorem AtRow.progress {D : Row → Prop} {X B : Int} {s : State}
    (h : AtRow D X B s) (hr : Roster D) (ha : (B+1)%2 = axisParity s)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10)
    (hn : ∀ j, ¬ AtSeed B (run s j)) :
    ∃ j, 0 < j ∧ AtRow D X B (run s j) := by
  obtain ⟨r,a,hr',ha',hc,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := by
      intro p hp hl hu
      change flip s.board s.pos p = _
      rw [flip_other _ (show p ≠ s.pos by intro h; subst p; omega)]
      exact hc _ hp hl hu
    have hz' : CellMask (X+1) B (step s).board r.z := hz.west (by omega)
    refine ⟨1,by decide,r,a,hr',ha',hc',hz',Or.inl ⟨hA,?_⟩⟩
    by_cases hw' : (step s).pos.1 < X
    · exact Or.inl hw'
    · exact Or.inr (launch_mem hw (by omega : X ≤ (step s).pos.1) (hs 0).1 (hs 1).2 ha)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.left r hr'
    simp only [leftCheck, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [← hd] at ht
    exact ⟨2,by decide,transfer_at_row (s := s) hr' hA ha' hc hz hx (by rw [hd];rfl) hs ht⟩
  · have hy := Lanes.east_mem hA
    obtain ⟨f,t,ht,hcheck⟩ := hr.right r hr' _ hy
    have hnz : r.l.east (weight s.pos-B) ≠ 0 := by intro he; simp [he] at hA
    rw [rightCheck,ite_eq_right hnz,← hd] at hcheck
    cases he : go f r.z 0 (weight s.pos-B) s.dir with
    | wall => exact (go_wall_impossible hx hz hs he).elim
    | timeout => rw [he] at hcheck; contradiction
    | seed =>
      obtain ⟨j,_,hj⟩ := go_seed_witness hx hz he
      exact (hn j hj).elim
    | west z' y =>
      rw [he] at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨hkey,htransfer⟩ := hcheck
      have heq : z' = t.z := beq_iff_eq.mp hkey
      subst z'
      obtain ⟨j,_,_,hx',hd',hy',hc',hz'⟩ := go_west_witness hx hc hz he
      rw [← hd',← hy'] at htransfer
      have hs' (i : Nat) : B ≤ weight (run (run s j) i).pos ∧
          weight (run (run s j) i).pos ≤ B+10 := by rw [← run_add]; exact hs _
      refine ⟨j+2,by omega,?_⟩
      rw [run_add]
      exact transfer_at_row (s := run s j) ht hA ha' hc' hz' hx' (by rw [hd'];rfl) hs' htransfer

theorem roster_hits_seed {D : Row → Prop} {X B : Int} {s : State}
    (hr : Roster D) (hw : s.pos.1 < X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10)
    (he : ∃ T, ∀ j, T ≤ j → X+1 < (run s j).pos.1) :
    ∃ n, AtSeed B (run s n) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,hr',hz,hA⟩ := hr.start
  have hi : AtRow D X B s := by
    have h := hb.splitColumn
    refine ⟨r,0,hr',by decide,h.1,?_,Or.inl ⟨hA,Or.inl hw⟩⟩
    rw [hz]
    exact h.2
  have unbounded (N : Nat) : ∃ j, N ≤ j ∧ AtRow D X B (run s j) := by
    induction N with
    | zero => exact ⟨0,by decide,hi⟩
    | succ n ih =>
      obtain ⟨i,hi',hi⟩ := ih
      obtain ⟨j,hj,hh⟩ := hi.progress hr (ha.trans (axisParity_run s i).symm)
        (fun t => by rw [← run_add]; exact hs _)
        (fun t h => hn ⟨i+t,by rwa [run_add]⟩)
      exact ⟨i+j,by omega,by rwa [run_add]⟩
  obtain ⟨T,hT⟩ := he
  obtain ⟨j,hj,hrow⟩ := unbounded T
  exact Int.not_le_of_gt (hT j hj) hrow.bound

theorem east_standard_of_roster {D : Row → Prop} {B : Int} {s : State}
    (hr : Roster D) (hf : FiniteSupport s.board)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10)
    (he : EscapesEast s) : ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨X,hw,hw'⟩ := fresh_east_cut hf
  have hb : CellMask X B s.board 0 := by
    intro p hp _ _
    simp [hw' p hp]
  have ha := WhiteBarrier.tight_strip_axis s hf B 0 (fun j _ => hs j)
  obtain ⟨n,hy,hd,hm⟩ := roster_hits_seed hr hw hb ha hs (he (X+1))
  obtain ⟨t,ht⟩ := canonical_seed (s := run s n) rfl hy hd hm
  exact ⟨n+t,standard_of_suffix ht⟩

theorem standard_of_roster {D : Row → Prop} {B : Int} {s : State}
    (hr : Roster D) (hf : FiniteSupport s.board)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, (v = (2,-2) ∨ v = (-2,2)) ∧ StandardHighwayFrom s T v := by
  rcases strip_escapes_one_end s B 10 hs with he | hw
  · obtain ⟨T,hT⟩ := east_standard_of_roster hr hf hs he
    exact ⟨T,_,Or.inl rfl,hT⟩
  · have hs' (j : Nat) : -B-10 ≤ weight (run (rotateState .south s) j).pos ∧
        weight (run (rotateState .south s) j).pos ≤ -B-10+10 := by
      rw [rotate_run]
      have h := hs j
      simp only [weight,rotateState,rotatePoint] at h ⊢
      omega
    have he' : EscapesEast (rotateState .south s) := by
      intro x
      obtain ⟨n,hn⟩ := hw (-x)
      refine ⟨n,?_⟩
      intro t ht
      rw [rotate_run]
      change x < -(run s t).pos.1
      have := hn t ht
      omega
    obtain ⟨T,hT⟩ := east_standard_of_roster hr (finiteSupport_rotate hf .south) hs' he'
    have h := hT.rotate .south
    rw [rotate_south_twice] at h
    exact ⟨T,(-2,2),Or.inr rfl,h⟩

theorem eventual_standard_of_roster {D : Row → Prop} {s : State}
    (hr : Roster D) (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  have hs' (j : Nat) : B ≤ weight (run (run s N) j).pos ∧
      weight (run (run s N) j).pos ≤ B+10 := by rw [← run_add]; exact hs _ (by omega)
  obtain ⟨t,v,hv,hh⟩ := standard_of_roster hr (finiteSupport_run s hf N) hs'
  exact ⟨N+t,v,by rcases hv with rfl | rfl <;> simp [DiagonalDrift],standard_of_suffix hh⟩

theorem eventual_standard_of_rosterCheck {n f : Nat} {rows : Nat → Row}
    {target : Nat → Int → Nat} {s : State}
    (h : rosterCheck n f rows target = true) (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  eventual_standard_of_roster (roster_of_check h) hf B N hs

#print axioms AtRow.progress
#print axioms roster_hits_seed
#print axioms eventual_standard_of_rosterCheck
end LangtonsAnt.WidthTen
