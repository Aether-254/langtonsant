import EightSpan
import EightWindow

/-!
# Forcing visible extrema and midpoint recovery

The older endpoint is far from both new active axes. The stripe
ledger forces black cells near the current midpoint in both axes,
even if particular named markers from earlier phases were erased.
-/
namespace LangtonsAnt.Pigment.Eight
open Palette BoardTrace Seal
set_option maxHeartbeats 0
variable {s t : FiniteState} {ps : List Point} {n k : Nat} {X Y : Int}

theorem high (d : Side 8 t.toState.board ps) (p : Point) (m : p∈t.black) :
    p.1≤Frame.peak ps ∧ -p.2≤Frame.depth ps := by
  by_cases e : p∈ps
  · exact ⟨Frame.le_peak e,Frame.le_depth e⟩
  have u := d.hidden p (by simp [FiniteState.toState,m]) e
  omega

theorem Span.lowest (a : Span k X Y t.toState) (d : Side 8 t.toState.board ps)
    (rel : run s.toState n=t.toState) (old : radius s≤k) :
    X-1≤Frame.peak ps ∧ -Y-4≤Frame.depth ps := by
  have far := a.far
  have l : 0<level (X-1) t.black := by
    rw [level_eq rel old (by omega)]
    have b := a.right
    unfold clip remainder
    omega
  have r : 0<level (-Y-4) (t.rotate .west).black := by
    rw [level_eq (rotate_later rel .west) (R:=k) (by rw [radius_rotate];exact old)
      (by omega),midpoint_west]
    have b := a.down
    unfold clip remainder
    omega
  obtain ⟨p,m,e⟩ := level_present l
  obtain ⟨q,m',e'⟩ := level_present r
  obtain ⟨w,g,rfl⟩ := List.mem_map.mp m'
  have a1 := (high d p m).1
  have a2 := (high d w g).2
  change -w.2= -Y-4 at e'
  omega

theorem Span.highest (a : Span k X Y t.toState) (d : Side 8 t.toState.board ps) :
    extent ps≤3*k ∧ Frame.peak ps≤X+7 ∧ 2*(Frame.peak ps-7)≤(middle t.toState).1 ∧
      Frame.depth ps≤ -Y+3 := by
  have far := a.far
  have right := a.right
  have size : extent ps≤3*k := by
    apply radius_le
    intro p h
    rcases List.mem_cons.mp h with e|e
    · rw [e];simp [proxy,norm]
    exact (a.ink p (d.sub _ e)).1
  refine ⟨size,?_⟩
  have x : Frame.peak ps≤X+7 ∧ 2*(Frame.peak ps-7)≤(middle t.toState).1 := by
    obtain ⟨p,m,e⟩ := tip_attained (proxy ps)
    change p.1=Frame.peak ps at e
    rw [←e]
    rcases List.mem_cons.mp m with z|z
    · rw [z];simp only [proxy];omega
    have h := a.ink p (d.sub _ z)
    exact ⟨h.2.1,h.2.2.2⟩
  refine ⟨x.1,x.2,?_⟩
  obtain ⟨p,m,e⟩ := tip_attained (proxy (ps.map (rotatePoint .west)))
  change p.1=Frame.depth ps at e
  rw [←e]
  rcases List.mem_cons.mp m with z|z
  · rw [z];simp only [proxy];omega
  obtain ⟨q,g,rfl⟩ := List.mem_map.mp z
  have h := (a.ink q (d.sub _ g)).2.2.1
  simp only [rotatePoint]
  omega

theorem Span.found (a : Span k X Y t.toState) (d : Side 8 t.toState.board ps)
    (rel : run s.toState n=t.toState) (old : radius s≤k) : Found t.toState ps := by
  have lo := a.lowest d rel old
  have hi := a.highest d
  have y := a.down
  have far := a.far
  unfold Found Clear gate low
  exact ⟨by omega,by omega,by omega,a.soon _ (by omega)⟩

theorem Span.detect (a : Span k X Y t.toState) (d : Side 8 t.toState.board ps)
    (rel : run s.toState n=t.toState) (old : 2*radius s≤k) : look ps=true := by
  have lo := (a.lowest d rel (by omega)).1
  have far := a.far
  have e : Frame.peak ps≤extent ps := by
    obtain ⟨p,m,q⟩ := tip_attained (proxy ps)
    change p.1=Frame.peak ps at q
    have h : norm p≤extent ps := norm_le m
    unfold norm at h
    omega
  exact (look_iff d rel (by omega)).mpr (a.found d rel (by omega))

#print axioms Span.lowest
#print axioms Span.highest
#print axioms Span.found
#print axioms Span.detect
end LangtonsAnt.Pigment.Eight
