import FasciaReplay
import WallWhite

/-!
The auxiliary replay is used only to discharge an actual wall outcome.
On a west return the exact first-stop semantics preserve the reserve
rows. This freshness is carried through every excursion, not reset.
-/
namespace LangtonsAnt.Oblique.Fascia
open WidthTen DiagonalStrip

variable {s : State} {X B : Int} {D : Row → Prop} {k : Nat}

private theorem west {f z a : Nat} {y : Int}
    (hw : Physical (X+1) B f s (.west z y))
    (hx : s.pos.1 < X+1 → s.pos.1 = X ∧ s.dir = .west)
    (ha : ColMask X B s.board a) (hc : Clear X B s.board) :
    ∃ j, (run s j).pos.1 = X ∧ (run s j).dir = .west ∧ weight (run s j).pos-B = y ∧
      ColMask X B (run s j).board a ∧ CellMask (X+1) B (run s j).board z ∧
      Clear X B (run s j).board := by
  induction f generalizing s with
  | zero => exact Outcome.noConfusion hw
  | succ f ih =>
    by_cases hh : weight s.pos < B ∨ B+10 < weight s.pos
    · simp [Physical,hh] at hw
    by_cases hl : s.pos.1 < X+1
    · rw [Physical,ite_eq_right hh,ite_eq_left hl] at hw
      obtain ⟨m,hm,he⟩ := hw
      cases he
      exact ⟨0,(hx hl).1,(hx hl).2,rfl,ha,hm,hc⟩
    rw [Physical,ite_eq_right hh,ite_eq_right hl] at hw
    rcases hw with ⟨_,he⟩ | ⟨_,hw⟩
    · exact Outcome.noConfusion he
    have hstep : (step s).pos.1 < X+1 → (step s).pos.1 = X ∧ (step s).dir = .west := by
      have hv : (step s).pos = move s.pos (step s).dir := rfl
      rw [hv]
      cases (step s).dir <;> simp [move] <;> omega
    obtain ⟨j,hj⟩ := ih hw hstep (Mirror.keep_column ha (by omega)) (hc.keep (.inr (by omega)))
    exact ⟨1+j,by rw [run_add]; exact hj⟩

private theorem two (hg : Guard X B s) (hc : Clear X B s.board) (hx : s.pos.1=X) :
    Corridor s X B 2 ∧ Clear X B (step (step s)).board := by
  have h := hg.inner.first_two (by decide) hx
  exact ⟨fun i hi _ => h i hi,
    (hc.keep (p:=s.pos) (.inl (by omega))).keep (p:=(step s).pos) (.inr (h 1 (by decide)).2)⟩

private theorem advance (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (h : AtRow D X B s) (hc : Clear X B s.board) (ha : (B+1)%2 = axisParity s)
    (hg : Guard X B s) (hn : ∀ j, ¬AtSeed B (run s j)) :
    ∃ j, 0 < j ∧ AtRow D X B (run s j) ∧ Clear X B (run s j).board := by
  obtain ⟨r,a,hr',ha',hcol,hz,hcase⟩ := h
  rcases hcase with ⟨hA,hw|⟨hx,hd,hy⟩⟩ | ⟨hx,hd,hA⟩
  · have hc' : ColMask X B (step s).board a := Mirror.keep_column hcol (by omega)
    have hz' : CellMask (X+1) B (step s).board r.z := hz.west (by omega)
    refine ⟨1,by decide,⟨r,a,hr',ha',hc',hz',Or.inl ⟨hA,?_⟩⟩,hc.keep (p:=s.pos) (.inl (by omega))⟩
    by_cases hw' : (step s).pos.1 < X
    · exact Or.inl hw'
    have ht := crossing_displacement s 1
    rw [show run s 1 = step s by rfl] at ht
    have hb := hg.inner 0 (show X-1 ≤ s.pos.1 by omega) (show s.pos.1 ≤ X+6 by omega)
    have hb' := hg.inner 1 (show X-1 ≤ (step s).pos.1 by omega) (show (step s).pos.1 ≤ X+6 by omega)
    exact Or.inr (launch_mem hw (by omega : X ≤ (step s).pos.1) hb.1 hb'.2 ha)
  · have hnz : r.l.w ≠ 0 := by intro he; simp [he] at hA
    have hl := hr.left r hr'
    simp only [leftCheck,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at hl
    have ht := (hl.resolve_left hnz) _ hy
    rw [← hd] at ht
    obtain ⟨hcor,hc'⟩ := two hg hc hx
    exact ⟨2,by decide,footprint_transfer (s := s) hr' hA ha' hcol hz hx
      (by rw [hd];rfl) hcor (by decide) ht,hc'⟩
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
      have hno := no_wall hg hc scene (hs r hr' _ hy hnz)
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
      have hp := (go_exact hz (2*k+1) (.west t.z y)).mp (by simpa only [hx,Int.sub_self] using he)
      obtain ⟨j,hx',hd',hy',hcol',hz',hc'⟩ := west hp (by omega) hcol hc
      obtain ⟨hcor,hkeep⟩ := two (hg.after j) hc' hx'
      rw [← hd',← hy'] at htransfer
      refine ⟨j+2,by omega,?_⟩
      rw [run_add]
      exact ⟨footprint_transfer (s:=run s j) ht hA ha' hcol' hz' hx'
        (by rw [hd'];rfl) hcor (by decide) htransfer,hkeep⟩

theorem seed (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (hw : s.pos.1 < X) (hf : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (ha : (B+1)%2 = axisParity s) (hg : Guard X B s) (he : EscapesEast s) :
    ∃ n, AtSeed B (run s n) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,hr',hz,hA⟩ := hr.start
  have hb : CellMask X B s.board 0 := by intro p hp _ _; simp [hf p hp]
  have hi : AtRow D X B s := by
    have h := hb.splitColumn
    refine ⟨r,0,hr',by decide,h.1,?_,Or.inl ⟨hA,Or.inl hw⟩⟩
    rw [hz]
    exact h.2
  have hc : Clear X B s.board := fun p h _ _ _ => hf p (by omega)
  have unbounded (N : Nat) :
      ∃ j, N ≤ j ∧ AtRow D X B (run s j) ∧ Clear X B (run s j).board := by
    induction N with
    | zero => exact ⟨0,by decide,hi,hc⟩
    | succ n ih =>
      obtain ⟨i,hi',hi,hc'⟩ := ih
      obtain ⟨j,hj,hh⟩ := advance hr htm hs hi hc' (ha.trans (axisParity_run s i).symm)
        (hg.after i) (fun t h => hn ⟨i+t,by rwa [run_add]⟩)
      exact ⟨i+j,by omega,by rwa [run_add]⟩
  obtain ⟨T,hT⟩ := he (X+1)
  obtain ⟨j,hj,hrow,_⟩ := unbounded T
  exact Int.not_le_of_gt (hT j hj) hrow.bound

end LangtonsAnt.Oblique.Fascia
