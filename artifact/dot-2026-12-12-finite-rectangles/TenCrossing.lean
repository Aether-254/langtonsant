import TenRosterChunks

/-!
A finite crossing criterion from a replay-budgeted roster. No infinite-tail
hypothesis is used: the portion of the trajectory west of X-1 can be
arbitrary, and only the half-strip east of X must initially be white.
-/
namespace LangtonsAnt.WidthTen

def Corridor (s : State) (X B : Int) (N : Nat) : Prop :=
  ∀ i, i ≤ N → X-1 ≤ (run s i).pos.1 →
    B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+10

theorem Corridor.tail {s : State} {X B : Int} {N i : Nat}
    (h : Corridor s X B N) (hi : i ≤ N) : Corridor (run s i) X B (N-i) := by
  intro j hj
  rw [← run_add]
  exact h _ (by omega)

private def phase (d : Direction) : Int := if d.horizontal then 1 else 0

private theorem step_displacement (s : State) :
    2*((step s).pos.1 - s.pos.1) ≤ 1 + phase (step s).dir - phase s.dir ∧
    2*(s.pos.1 - (step s).pos.1) ≤ 1 + phase (step s).dir - phase s.dir := by
  cases hd : s.dir <;> cases hb : s.board s.pos <;>
    simp [step,hd,hb,turn,Direction.right,Direction.left,phase,Direction.horizontal,move] <;> omega

theorem crossing_displacement (s : State) (i : Nat) :
    2*((run s i).pos.1 - s.pos.1) ≤ i + 1 ∧
    2*(s.pos.1 - (run s i).pos.1) ≤ i + 1 := by
  have h (n : Nat) :
      2*((run s n).pos.1 - s.pos.1) ≤ (n : Int) + phase (run s n).dir - phase s.dir ∧
      2*(s.pos.1 - (run s n).pos.1) ≤ (n : Int) + phase (run s n).dir - phase s.dir := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [run_succ]
      have := step_displacement (run s n)
      omega
  have hi := h i
  have hp : ∀ d, 0 ≤ phase d ∧ phase d ≤ 1 := by intro d; unfold phase; split <;> omega
  have := hp s.dir
  have := hp (run s i).dir
  omega

private theorem local_wall_hit {s : State} {X B : Int} {f : Nat}
    (hx : X ≤ s.pos.1) (h : Physical (X+1) B f s .wall) :
    ∃ j < f, X ≤ (run s j).pos.1 ∧
      (weight (run s j).pos < B ∨ B+10 < weight (run s j).pos) := by
  induction f generalizing s with
  | zero => exact Outcome.noConfusion h
  | succ f ih =>
    by_cases hw : weight s.pos < B ∨ B+10 < weight s.pos
    · exact ⟨0,by omega,hx,hw⟩
    by_cases hcut : s.pos.1 < X+1
    · rw [Physical,ite_eq_right hw,ite_eq_left hcut] at h
      obtain ⟨_,_,he⟩ := h
      exact Outcome.noConfusion he
    rw [Physical,ite_eq_right hw,ite_eq_right hcut] at h
    rcases h with ⟨_,he⟩ | ⟨_,hn⟩
    · exact Outcome.noConfusion he
    have hb := crossing_displacement s 1
    rw [show run s 1 = step s by rfl] at hb
    obtain ⟨j,hj,hx',hw'⟩ := ih (by omega : X ≤ (step s).pos.1) hn
    refine ⟨1+j,by omega,?_⟩
    rw [run_add]
    exact ⟨hx',hw'⟩

private theorem local_transfer {D : Row → Prop} {X B : Int} {a A : Nat} {s : State} {r : Row}
    {N : Nat} (hr : D r) (hA : A.testBit a = true) (ha : a < 2048)
    (hc : ColMask X B s.board a) (hz : CellMask (X+1) B s.board r.z)
    (hx : s.pos.1 = X) (hd : s.dir.horizontal = true)
    (hs : Corridor s X B N) (hN : 2 ≤ N)
    (ht : transfer A r.l (weight s.pos-B) s.dir = true) :
    AtRow D X B (step (step s)) := by
  have hb (i : Nat) (hi : i ≤ 2) : B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+10 :=
    hs i (by omega) (by have := crossing_displacement s i; omega)
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ :=
    pair_step hc hz hx hd (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide))
  have hs' : B ≤ weight s.pos ∧ weight s.pos ≤ B+10 := hb 0 (by decide)
  obtain ⟨ha',hA'⟩ := transfer_sound ht hA ha (by omega) hv hg
  refine ⟨_,_,hr,ha',hc',hz',?_⟩
  rw [← hd'] at hx' hh hA'
  rw [← hy'] at hA'
  cases he : (step (step s)).dir <;> rw [he] at hh hx' hA'
  · contradiction
  · exact Or.inr ⟨hx',he,hA'⟩
  · contradiction
  · change (step (step s)).pos.1 = X + (-1) at hx'
    exact Or.inl ⟨hA',Or.inl (by omega)⟩

/-- Unlike Roster.right, all successful replays must use the displayed
uniform budget. No extra replay is required to extract this from chunks. -/
def TimedRight (D : Row → Prop) (k : Nat) : Prop :=
  ∀ r, D r → ∀ y ∈ launches, ∃ t, D t ∧ rightCheck (2*k+1) r t y = true

theorem timedRight_of_chunks {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k rows target j = true) :
    TimedRight (RowAt rows n) k := by
  rintro _ ⟨i,hi,rfl⟩ y hy
  have h := row_of_chunks hw hc hi
  simp only [rowCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨hj,he⟩ := h.2 y hy
  exact ⟨rows (target i y),⟨_,hj,rfl⟩,he⟩

theorem AtRow.progress_timed {D : Row → Prop} {X B : Int} {s : State} {N k : Nat}
    (h : AtRow D X B s) (hr : Roster D) (hu : TimedRight D k) (ha : (B+1)%2 = axisParity s)
    (hs : Corridor s X B N) (hN : 2*k+2 ≤ N)
    (hn : ∀ j ≤ N, ¬ AtSeed B (run s j)) :
    ∃ j, 0 < j ∧ j ≤ 2*k+2 ∧ AtRow D X B (run s j) := by
  obtain ⟨r,a,hr',ha',hc,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := by
      intro p hp hl hv
      change flip s.board s.pos p = _
      rw [flip_other _ (show p ≠ s.pos by intro h; subst p; omega)]
      exact hc _ hp hl hv
    have hz' : CellMask (X+1) B (step s).board r.z := hz.west (by omega)
    refine ⟨1,by decide,by omega,r,a,hr',ha',hc',hz',Or.inl ⟨hA,?_⟩⟩
    by_cases hw' : (step s).pos.1 < X
    · exact Or.inl hw'
    have hb := crossing_displacement s 1
    rw [show run s 1 = step s by rfl] at hb
    have hlo : X-1 ≤ s.pos.1 := by omega
    have hhi : X-1 ≤ (step s).pos.1 := by omega
    exact Or.inr (launch_mem hw (by omega : X ≤ (step s).pos.1)
      (hs 0 (by omega) hlo).1 (hs 1 (by omega) hhi).2 ha)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.left r hr'
    simp only [leftCheck, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [← hd] at ht
    exact ⟨2,by decide,by omega,local_transfer (s := s) hr' hA ha' hc hz hx
      (by rw [hd];rfl) hs (by omega) ht⟩
  · have hy := Lanes.east_mem hA
    obtain ⟨t,ht,hcheck⟩ := hu r hr' _ hy
    have hnz : r.l.east (weight s.pos-B) ≠ 0 := by intro he; simp [he] at hA
    rw [rightCheck,ite_eq_right hnz,← hd] at hcheck
    cases he : go (2*k+1) r.z 0 (weight s.pos-B) s.dir with
    | wall =>
      have hp := (go_exact hz (2*k+1) .wall).1 (by simpa only [hx,Int.sub_self] using he)
      obtain ⟨j,hj,hx',hw⟩ := local_wall_hit (by omega : X ≤ s.pos.1) hp
      have := hs j (by omega) (by omega)
      omega
    | timeout => rw [he] at hcheck; contradiction
    | seed =>
      obtain ⟨j,hj,hseed⟩ := go_seed_witness hx hz he
      exact (hn j (by omega) hseed).elim
    | west z' y =>
      rw [he] at hcheck
      simp only [Bool.and_eq_true] at hcheck
      obtain ⟨hkey,htransfer⟩ := hcheck
      have heq : z' = t.z := beq_iff_eq.mp hkey
      subst z'
      obtain ⟨j,hj,_,hx',hd',hy',hc',hz'⟩ := go_west_witness hx hc hz he
      rw [← hd',← hy'] at htransfer
      refine ⟨j+2,by omega,by omega,?_⟩
      rw [run_add]
      exact local_transfer (s := run s j) ht hA ha' hc' hz' hx' (by rw [hd'];rfl)
        (hs.tail (by omega : j ≤ N)) (by omega) htransfer

/-- At checkpoints the current column is at most X+1. With fewer than
2k+2 steps left, at most k+1 additional columns can be crossed. -/
theorem AtRow.endpoint_bound {D : Row → Prop} {X B : Int} {s : State} {N k : Nat}
    (h : AtRow D X B s) (hr : Roster D) (hu : TimedRight D k) (ha : (B+1)%2 = axisParity s)
    (hs : Corridor s X B N) (hn : ∀ j ≤ N, ¬ AtSeed B (run s j)) :
    (run s N).pos.1 ≤ X + k + 2 := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    by_cases hN : 2*k+2 ≤ N
    · obtain ⟨j,hj,hj',h'⟩ := h.progress_timed hr hu ha hs hN hn
      have hu' := ih (N-j) (by omega) h' (ha.trans (axisParity_run s j).symm)
        (hs.tail (by omega)) (fun i hi => by rw [← run_add]; exact hn _ (by omega))
      rwa [← run_add,show j+(N-j)=N by omega] at hu'
    · have := h.bound
      have := crossing_displacement s N
      omega

theorem finite_crossing_seed {D : Row → Prop} {X B : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hw : s.pos.1 < X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s) (hs : Corridor s X B N)
    (he : X + k + 3 ≤ (run s N).pos.1) :
    ∃ j ≤ N, AtSeed B (run s j) := by
  obtain ⟨r,hr',hz,hA⟩ := hr.start
  have hi : AtRow D X B s := by
    have h := hb.splitColumn
    refine ⟨r,0,hr',by decide,h.1,?_,Or.inl ⟨hA,Or.inl hw⟩⟩
    rw [hz]
    exact h.2
  apply Classical.byContradiction
  intro hn
  have := hi.endpoint_bound hr hu ha hs (fun j hj h => hn ⟨j,hj,h⟩)
  omega

/-- A finite record advance alone forces the full infinite canonical tail.
At k=217 the endpoint requirement is x ≥ X+220. No finite-support or
later confinement assumption is needed. -/
theorem finite_crossing_standard {D : Row → Prop} {X B : Int} {s : State} {N k : Nat}
    (hr : Roster D) (hu : TimedRight D k) (hw : s.pos.1 < X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s) (hs : Corridor s X B N)
    (he : X + k + 3 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨n,_,hy,hd,hm⟩ := finite_crossing_seed hr hu hw hb ha hs he
  obtain ⟨t,h⟩ := canonical_seed (s := run s n) rfl hy hd hm
  exact ⟨n+t,standard_of_suffix h⟩

theorem finite_crossing_of_chunks {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w) (hn : 0 < n) (hz : (rows 0).z = 0) (h0 : (rows 0).l.w.testBit 0 = true)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k rows target j = true)
    {X B : Int} {s : State} {N : Nat}
    (hwest : s.pos.1 < X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s) (hs : Corridor s X B N)
    (he : X + k + 3 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) :=
  finite_crossing_standard (roster_of_chunks hw hn hz h0 hc) (timedRight_of_chunks hw hc)
    hwest hb ha hs he

#print axioms timedRight_of_chunks
#print axioms finite_crossing_seed
#print axioms finite_crossing_standard
#print axioms finite_crossing_of_chunks

end LangtonsAnt.WidthTen
