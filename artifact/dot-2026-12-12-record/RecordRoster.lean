import RecordSound

namespace LangtonsAnt.Oblique.Record
open WidthTen DiagonalStrip

variable {D : Row → Prop} {s : State} {X B : Int} {k N : Nat}

private theorem east_step (hr : Roster D) (htm : TimedRight D k)
    (hs : Safe k D) (h : AtRow D X B s) (ha : (B+1)%2 = axisParity s)
    (hg : Stop s X B N) (hn : ∀ j, ¬AtSeed B (run s j)) :
    ∃ j, 0 < j ∧ j ≤ N ∧ AtRow D X B (run s j) := by
  have hrm := hg.room h.bound
  obtain ⟨r,a,hr',ha',hc,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := Mirror.keep_column hc (by omega)
    have hz' : CellMask (X+1) B (step s).board r.z := hz.west (by omega)
    refine ⟨1,by decide,by omega,r,a,hr',ha',hc',hz',Or.inl ⟨hA,?_⟩⟩
    by_cases hw' : (step s).pos.1 < X
    · exact Or.inl hw'
    have ht := crossing_displacement s 1
    rw [show run s 1 = step s by rfl] at ht
    have hb := hg.band 0 (by omega) (show X-1 ≤ s.pos.1 by omega)
    have hb' := hg.band 1 (by omega) (show X-1 ≤ (step s).pos.1 by omega)
    exact Or.inr (launch_mem hw (by omega : X ≤ (step s).pos.1) hb.1 hb'.2 ha)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.left r hr'
    simp only [leftCheck,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [← hd] at ht
    exact ⟨2,by decide,by omega,footprint_transfer (s := s) hr' hA ha' hc hz hx
      (by rw [hd];rfl) (hg.corridor hx) (by decide) ht⟩
  · have hy := Lanes.east_mem hA
    obtain ⟨t,ht,hcheck⟩ := htm r hr' _ hy
    have hnz : r.l.east (weight s.pos-B) ≠ 0 := by intro he; simp [he] at hA
    rw [rightCheck,ite_eq_right hnz,← hd] at hcheck
    cases he : go (2*k+1) r.z 0 (weight s.pos-B) s.dir with
    | wall =>
      have ht₀ : 0 ≤ weight s.pos-B := by
        simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
        omega
      have scene : Wall.Scene false X B s r.z 1 ((weight s.pos-B).toNat+1) true :=
        ⟨hz,hx,by omega,hd⟩
      have hno := hg.no_wall scene (hs r hr' _ hy hnz (hg.fresh_bit hz))
      change goNat k r.z 1 ((weight s.pos-B).toNat+1) true ≠ .wall at hno
      rw [goNat_atLaunch,Int.toNat_of_nonneg ht₀,← hd] at hno
      exact (hno he).elim
    | timeout => rw [he] at hcheck; contradiction
    | seed =>
      obtain ⟨j,_,hj⟩ := go_seed_witness hx hz he
      exact (hn j hj).elim
    | west z' y =>
      rw [he] at hcheck
      simp only [Bool.and_eq_true,beq_iff_eq] at hcheck
      obtain ⟨hkey,htransfer⟩ := hcheck
      subst z'
      obtain ⟨j,hj,hx',hd',hy',hc',hz'⟩ := hg.west hx hc hz he
      have h' := hg.after hj
      have := h'.room (by omega)
      rw [← hd',← hy'] at htransfer
      refine ⟨j+2,by omega,by omega,?_⟩
      rw [run_add]
      exact footprint_transfer (s := run s j) ht hA ha' hc' hz' hx'
        (by rw [hd'];rfl) (h'.corridor hx') (by decide) htransfer

theorem seed (hr : Roster D) (htm : TimedRight D k)
    (hs : Safe k D) (hw : s.pos.1 < X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s) (hg : Stop s X B N) :
    ∃ n, AtSeed B (run s n) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,hr',hz,hA⟩ := hr.start
  have hi : AtRow D X B s := by
    have h := hb.splitColumn
    refine ⟨r,0,hr',by decide,h.1,?_,Or.inl ⟨hA,Or.inl hw⟩⟩
    rw [hz]
    exact h.2
  have unbounded (m : Nat) : ∃ j, m ≤ j ∧ j ≤ N ∧ AtRow D X B (run s j) := by
    induction m with
    | zero => exact ⟨0,by decide,by omega,hi⟩
    | succ m ih =>
      obtain ⟨i,hi',hiN,hi⟩ := ih
      obtain ⟨j,hj,hjN,hh⟩ := east_step hr htm hs hi (ha.trans (axisParity_run s i).symm)
        (hg.after hiN) (fun t h => hn ⟨i+t,by rwa [run_add]⟩)
      exact ⟨i+j,by omega,by omega,by rwa [run_add]⟩
  obtain ⟨j,hj,hj',_⟩ := unbounded (N+1)
  omega

end LangtonsAnt.Oblique.Record
