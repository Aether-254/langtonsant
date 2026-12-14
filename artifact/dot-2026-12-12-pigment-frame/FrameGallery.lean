import FrameTrail

/-!
# Late snapshot geometry in the oriented frame

Except in a fixed box around the original finite disturbance, every
black point is in the same strip and behind the advancing block in
both coordinates. The previous block forces an actual black point
near the eastern edge: an endpoint-head explanation for that mark
would contradict the strict corner inequality of the current block.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette TraceHull
set_option maxHeartbeats 0
variable {s t : FiniteState} {a b : Int} {C T n : Nat}

def Lane (a b : Int) (p : Point) : Prop :=
  p.1≤a+7 ∧ b-3≤p.2 ∧ a+b-1≤weight p ∧ weight p≤a+b+9

structure Gallery (s t : FiniteState) (C : Nat) (a b : Int) : Prop where
  old : radius s≤C
  far : 4*((C:Int)+(a+b).natAbs+200)≤a
  pose : Box a b t.pos
  black : ∀ p∈t.black, norm p≤C ∨ (-(C:Int)≤p.1 ∧ Lane a b p)
  marker : ∃ p∈t.black, a+5≤p.1

theorem marked (h : Box a b t.pos) (far : (radius s:Int)<a)
    (rel : run s.toState n=t.toState)
    (past : ∃ i≤n, (run s.toState i).pos=(a+5,b+4)) :
    ∃ p∈t.black, a+5≤p.1 := by
  obtain ⟨i,hi,e⟩ := past
  obtain ⟨j,_,x,y,m⟩ := northeast s.toState n i hi
  rw [e] at x y
  let p := (run s.toState j).pos
  change a+5≤p.1 at x
  change b+4≤p.2 at y
  have off : p∉points s := by
    intro z
    have k := norm_le z
    unfold norm at k
    omega
  rw [rel] at m
  change Mark s.toState t.toState p at m
  rcases m with src|dst|flip
  · exact (off (List.mem_cons.mpr (Or.inl src))).elim
  · change p=t.pos at dst
    rw [dst] at x y
    unfold Box at h
    omega
  refine ⟨p,?_,x⟩
  have k : p∉s.black := fun z => off (List.mem_cons_of_mem _ z)
  simpa [FiniteState.toState,k] using flip

theorem Trail.lane {s : State} (h : Trail s T a b) {i : Nat} (hi : T≤i) (le : i≤n) :
    Lane (a+2*(((n-T)/104 : Nat):Int)) (b-2*(((n-T)/104 : Nat):Int)) (run s i).pos := by
  have a' := h.box i hi
  unfold Box at a'
  unfold Lane
  omega

theorem Trail.gallery (h : Trail s.toState T a b) :
    ∃ N, ∀ n≥N, ∀ t, run s.toState n=t.toState → ∃ C x y, Gallery s t C x y := by
  let past := (List.range T).map fun i => (run s.toState i).pos
  let C := radius s+extent past+a.natAbs
  let N := T+104*(4*(C+(a+b).natAbs+200)+a.natAbs+1)
  refine ⟨N,?_⟩
  intro n hn t rel
  let x := a+2*(((n-T)/104 : Nat):Int)
  let y := b-2*(((n-T)/104 : Nat):Int)
  have long : T+104≤n := by unfold N at hn;omega
  have far : 4*((C:Int)+(x+y).natAbs+200)≤x := by
    have e : x+y=a+b := by unfold x y;omega
    rw [e]
    unfold x
    unfold N at hn
    omega
  have old : radius s≤C := by unfold C;omega
  have pose : Box x y t.pos := by
    have e := h.box n (by omega)
    rw [rel] at e
    exact e
  refine ⟨C,x,y,old,far,pose,?_,marked pose (by omega) rel (h.previous long)⟩
  intro p hp
  by_cases touched : ∃ i<n, (run s.toState i).pos=p
  · obtain ⟨i,le,rfl⟩ := touched
    by_cases early : i<T
    · have mem : (run s.toState i).pos∈past :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr early,rfl⟩
      exact Or.inl (Nat.le_trans (within mem) (by unfold C;omega))
    refine Or.inr ⟨?_,h.lane (i:=i) (by omega) (Nat.le_of_lt le)⟩
    have l := h.box i (by omega)
    unfold Box at l
    unfold C
    omega
  have e := untouched s.toState n p (fun i hi hit => touched ⟨i,hi,hit⟩)
  rw [rel] at e
  have k : p∈s.black := by simpa [FiniteState.toState,hp] using e.symm
  exact Or.inl (Nat.le_trans (norm_le (s:=s) (List.mem_cons_of_mem _ k)) old)

#print axioms marked
#print axioms Trail.gallery
end LangtonsAnt.Pigment.Frame
