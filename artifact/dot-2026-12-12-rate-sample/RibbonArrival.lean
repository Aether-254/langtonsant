import RibbonArcs
import RibbonEightySeven

/-!
# Converting a single finite read block into a perpetual portal

The first 47 reads of the candidate block already determine the
orientation and depth of its corner. No additional orientation
assertion is required of the numerical target Eight.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint
open Entry

variable {s : State} {j : Nat}

private theorem walk_pose {t : Trace} (hp : t.p=s.pos) (hd : t.d=s.dir) (n : Nat) :
    (t.walk (reads s n)).p=(run s n).pos ∧ (t.walk (reads s n)).d=(run s n).dir := by
  induction n generalizing t s with
  | zero => exact ⟨hp,hd⟩
  | succ n ih =>
    rw [reads_cons,Nat.add_comm n 1,run_add]
    apply ih (t:=t.next (s.board s.pos))
    · rw [Trace.next,hp,hd];rfl
    rw [Trace.next,hd];rfl

private theorem pose47 :
    (Trace.origin.walk (arcWord.take 47)).p=(-1,6) ∧
    (Trace.origin.walk (arcWord.take 47)).d=.north := by decide +kernel

private theorem turn47 (s t : State)
    (hx : (-1,6)=rotatePoint (eastward s.dir)
      (t.pos.1-s.pos.1,t.pos.2-s.pos.2))
    (hd : Direction.north=rotateDir (eastward s.dir) t.dir) :
    t.dir=s.dir.left ∧ along t.dir t.pos=along t.dir s.pos+6 := by
  cases h : s.dir <;> cases h' : t.dir <;> rw [h,h'] at hd <;>
    first | contradiction | simp only [h,rotatePoint,eastward,Prod.mk.injEq,along,
        Direction.left,true_and] at hx ⊢ <;> omega

theorem departure (hr : ∀ i<47, readColor s i=standardColor (95+i)) :
    (run s 47).dir=s.dir.left ∧
    along (run s 47).dir (run s 47).pos=along (run s 47).dir s.pos+6 := by
  have hw : reads (view s) 47=arcWord.take 47 := by
    rw [view_word,reads,arcWord,←List.map_take,List.take_range,show min 47 104=47 by decide]
    apply List.map_congr_left
    intro i hi
    rw [hr i (List.mem_range.mp hi),standardColor_eq_certifiedColor,Stencil.bits]
  obtain ⟨hx,hy,_⟩ := view_spec s
  have hp := walk_pose (t:=Trace.origin) hx.symm hy.symm 47
  rw [hw,pose47.1,pose47.2,view,rotate_run] at hp
  change (-1,6)=rotatePoint (eastward s.dir) (run (center s) 47).pos ∧
    Direction.north=rotateDir (eastward s.dir) (run (center s) 47).dir at hp
  have turn (v : Point) (u : State) : (translate v u).dir=u.dir := rfl
  rw [center_pos,center,translate_run,turn] at hp
  exact turn47 s (run s 47) hp.1 hp.2

theorem corner (hr : ∀ i<47, readColor (run s j) i=standardColor (95+i)) :
    (chart s j true).positive=true ∧ depth s j true=5 := by
  obtain ⟨hd,hx⟩ := departure hr
  rw [←run_add] at hd hx
  unfold depth
  simp only [chart,Chart.positive,Chart.v,duration,ite_true,hd,decide_eq_true_eq,true_and]
  rw [hd] at hx
  omega

theorem last_portal (hb : Blank (run s j) (chart s j true))
    (hr : ∀ i<87, readColor s (j+i)=standardColor (95+i)) :
    Portal (view (run s j)) := by
  have hw : ∀ i<87, readColor (run s j) i=standardColor (95+i) := by
    intro i hi
    rw [readColor,←run_add]
    exact hr i hi
  obtain ⟨hs,hv⟩ := corner (j:=j) (s:=s) (fun i hi => hw i (by omega))
  exact portal_of_dots (perpendicular _ _ _) hs rfl (begin_u _ _ _) hv hb (enough87 hw)

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.departure
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.corner
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.last_portal
