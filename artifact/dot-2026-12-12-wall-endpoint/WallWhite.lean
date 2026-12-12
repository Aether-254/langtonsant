import WallSound
import TenFootprint

namespace LangtonsAnt.Oblique.Wall
open WidthTen DiagonalStrip

variable {D : Row → Prop} {s : State} {X B : Int} {k cap : Nat}

theorem Guarded.first_two (hg : Guarded X B cap s) (hcap : 1 ≤ cap) (hx : s.pos.1 = X)
    (i : Nat) (hi : i ≤ 2) : Mirror.Bounded B (run s i) := by
  have := crossing_displacement s i
  exact hg i (by omega) (by omega)

private theorem east_step (hr : Roster D) (htm : TimedRight D k) (hcap : 1 ≤ cap)
    (hs : Safe false cap k D) (h : AtRow D X B s) (ha : (B+1)%2 = axisParity s)
    (hg : Guarded X B cap s) (hn : ∀ j, ¬AtSeed B (run s j)) :
    ∃ j, 0 < j ∧ AtRow D X B (run s j) := by
  have corridor {t : State} (h : Guarded X B cap t) (hx : t.pos.1 = X) : Corridor t X B 2 :=
    fun i hi _ => h.first_two hcap hx i hi
  obtain ⟨r,a,hr',ha',hc,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := Mirror.keep_column hc (by omega)
    have hz' : CellMask (X+1) B (step s).board r.z := hz.west (by omega)
    refine ⟨1,by decide,r,a,hr',ha',hc',hz',Or.inl ⟨hA,?_⟩⟩
    by_cases hw' : (step s).pos.1 < X
    · exact Or.inl hw'
    have ht := crossing_displacement s 1
    rw [show run s 1 = step s by rfl] at ht
    have hb := hg 0 (show X-1 ≤ s.pos.1 by omega) (show s.pos.1 ≤ X+cap by omega)
    have hb' := hg 1 (show X-1 ≤ (step s).pos.1 by omega) (show (step s).pos.1 ≤ X+cap by omega)
    exact Or.inr (launch_mem hw (by omega : X ≤ (step s).pos.1) hb.1 hb'.2 ha)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.left r hr'
    simp only [leftCheck,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [← hd] at ht
    exact ⟨2,by decide,footprint_transfer (s := s) hr' hA ha' hc hz hx
      (by rw [hd];rfl) (corridor hg hx) (by decide) ht⟩
  · have hy := Lanes.east_mem hA
    obtain ⟨t,ht,hcheck⟩ := htm r hr' _ hy
    have hnz : r.l.east (weight s.pos-B) ≠ 0 := by intro he; simp [he] at hA
    rw [rightCheck,ite_eq_right hnz,← hd] at hcheck
    cases he : go (2*k+1) r.z 0 (weight s.pos-B) s.dir with
    | wall =>
      have ht₀ : 0 ≤ weight s.pos-B := by
        simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
        omega
      have scene : Scene false X B s r.z 1 ((weight s.pos-B).toNat+1) true :=
        ⟨hz,hx,by omega,hd⟩
      have hno := no_wall hg scene (hs r hr' _ hy hnz)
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
      obtain ⟨j,_,_,hx',hd',hy',hc',hz'⟩ := go_west_witness hx hc hz he
      rw [← hd',← hy'] at htransfer
      refine ⟨j+2,by omega,?_⟩
      rw [run_add]
      exact footprint_transfer (s := run s j) ht hA ha' hc' hz' hx'
        (by rw [hd'];rfl) (corridor (hg.after j) hx') (by decide) htransfer

theorem east_seed (hr : Roster D) (htm : TimedRight D k) (hcap : 1 ≤ cap)
    (hs : Safe false cap k D) (hw : s.pos.1 < X) (hb : CellMask X B s.board 0)
    (ha : (B+1)%2 = axisParity s) (hg : Guarded X B cap s)
    (he : EscapesEast s) : ∃ n, AtSeed B (run s n) := by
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
      obtain ⟨j,hj,hh⟩ := east_step hr htm hcap hs hi (ha.trans (axisParity_run s i).symm)
        (hg.after i) (fun t h => hn ⟨i+t,by rwa [run_add]⟩)
      exact ⟨i+j,by omega,by rwa [run_add]⟩
  obtain ⟨T,hT⟩ := he (X+1)
  obtain ⟨j,hj,hrow⟩ := unbounded T
  exact Int.not_le_of_gt (hT j hj) hrow.bound

#print axioms east_seed
end LangtonsAnt.Oblique.Wall
