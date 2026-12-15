import PulseView

/-!
# Alternating axes and horizontal reach of a short excursion

Over two steps each coordinate changes by precisely one up to sign.
The clock also keeps the parity of that displacement.
-/
namespace LangtonsAnt.FinitePassage.Pulse

private theorem two_steps (u : State) :
    (step (step u)).dir.horizontal=u.dir.horizontal ∧
    ((step (step u)).pos.1=u.pos.1+1 ∨ (step (step u)).pos.1=u.pos.1-1) := by
  have h : (step (step u)).dir.horizontal=u.dir.horizontal := by
    have flip (s : State) : (step s).dir.horizontal= !s.dir.horizontal := by
      cases hd : s.dir <;> cases hb : s.board s.pos <;>
        simp [step,hd,hb,turn,Direction.left,Direction.right,Direction.horizontal]
    rw [flip,flip,Bool.not_not]
  refine ⟨h,?_⟩
  change (move (step u).pos (step (step u)).dir).1=_ ∨
    (move (step u).pos (step (step u)).dir).1=_
  change (move (move u.pos (step u).dir) (turn ((step u).board (step u).pos) (step u).dir)).1=_ ∨
    (move (move u.pos (step u).dir) (turn ((step u).board (step u).pos) (step u).dir)).1=_
  cases (step u).dir <;> cases (step u).board (step u).pos <;>
    simp [move,turn,Direction.left,Direction.right]

theorem paired_travel (s : State) (i n : Nat) :
    let x := (run s i).pos.1
    let y := (run s (i+2*n)).pos.1
    (run s (i+2*n)).dir.horizontal=(run s i).dir.horizontal ∧
    x-(n:Int)≤y ∧ y≤x+n ∧ (y-x)%2=(n:Int)%2 := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := two_steps (run s (i+2*n))
    rw [←run_succ,←run_succ] at hp
    rw [show i+2*(n+1)=i+2*n+1+1 by omega]
    exact ⟨hp.1.trans ih.1,by omega⟩

theorem travel (s : State) {i j : Nat} (h : i≤j) :
    2*((run s j).pos.1-(run s i).pos.1)≤(j:Int)-i+1 ∧
    2*((run s i).pos.1-(run s j).pos.1)≤(j:Int)-i+1 := by
  let n := (j-i)/2
  have ht := paired_travel s i n
  dsimp only at ht
  have hn : i+2*n=j ∨ i+2*n+1=j := by unfold n;omega
  rcases hn with hn|hn
  · rw [hn] at ht;omega
  have hx := DiagonalStrip.x_step_bounds s (i+2*n)
  rw [hn] at hx
  omega

namespace View
variable (v : View)

theorem travel_x {i j : Nat} (h : i≤j) :
    2*(v.x j-v.x i)≤(j:Int)-i+1 ∧
    2*(v.x i-v.x j)≤(j:Int)-i+1 := travel v.s h

theorem horizontal_shift (t : Nat) :
    (v.facing (t+21)).horizontal= !(v.facing t).horizontal := by
  have hm := (paired_travel v.s (t+1) 10).1
  have flip (s : State) : (step s).dir.horizontal= !s.dir.horizontal := by
    cases hd : s.dir <;> cases hb : s.board s.pos <;>
      simp [step,hd,hb,turn,Direction.left,Direction.right,Direction.horizontal]
  unfold facing
  rw [show t+21=t+1+2*10 by omega,run_succ,flip,hm]

theorem x_motion (t : Nat) :
    v.x (t+1)=match v.facing t with
      | .east => v.x t+1
      | .west => v.x t-1
      | _ => v.x t := by
  change (move (run v.s t).pos (v.facing t)).1=_
  cases v.facing t <;> rfl

theorem crosses_horizontal {t : Nat} (h : v.crosses t) : (v.facing t).horizontal=true := by
  have hh := v.head_in t
  have hm := v.x_motion t
  unfold crosses at h
  cases hd : v.facing t <;> simp only [hd,Direction.horizontal] at hm ⊢ <;> omega

theorem horizontal_crosses {t : Nat} (h : v.front t)
    (hd : (v.facing t).horizontal=true) : v.crosses t := by
  rcases (v.front_iff t).mp h with h|h
  · exact h
  have hv := v.yaw.crosses_horizontal h
  rw [yaw_facing] at hv
  cases hh : v.facing t <;> simp [hh,Direction.right,Direction.horizontal] at hd hv

theorem east_at {t : Nat} (h : v.front t) (hd : v.facing t=.east) :
    v.x (t+1)=v.hi t+1 ∧ v.hi (t+1)=v.x (t+1) ∧ v.lo (t+1)=v.lo t := by
  have hc := v.horizontal_crosses h (by rw [hd];rfl)
  have hm := v.x_motion t
  rw [hd] at hm
  have hh := v.head_in t
  have he := v.edge_step t
  unfold crosses at hc
  change v.x (t+1)=v.x t+1 at hm
  have hx : v.lo t≤v.x (t+1) := by omega
  have hy : v.hi t≤v.x (t+1) := by omega
  rw [Int.min_eq_left hx,Int.max_eq_right hy] at he
  omega

theorem west_at {t : Nat} (h : v.front t) (hd : v.facing t=.west) :
    v.x (t+1)=v.lo t-1 ∧ v.lo (t+1)=v.x (t+1) ∧ v.hi (t+1)=v.hi t := by
  have hc := v.horizontal_crosses h (by rw [hd];rfl)
  have hm := v.x_motion t
  rw [hd] at hm
  have hh := v.head_in t
  have he := v.edge_step t
  unfold crosses at hc
  change v.x (t+1)=v.x t-1 at hm
  have hx : v.x (t+1)≤v.lo t := by omega
  have hy : v.x (t+1)≤v.hi t := by omega
  rw [Int.min_eq_right hx,Int.max_eq_left hy] at he
  omega

theorem same_facing {t : Nat} (hw : v.wide t) (h : v.front t) (h' : v.front (t+42))
    (hd : v.facing t=.east) : v.facing (t+42)=.east := by
  have hh := (paired_travel v.s (t+1) 21).1
  change (v.facing (t+42)).horizontal=(v.facing t).horizontal at hh
  rw [hd] at hh
  have hx := v.travel_x (show t+1≤t+42+1 by omega)
  have hl := v.nested (show t≤t+42 by omega)
  have he := (v.east_at h hd).1
  have hm := hw.1
  rw [span_eq] at hm
  have aux (d : Direction) (ha : d.horizontal=true) : d=.east ∨ d=.west := by
    cases d <;> simp [Direction.horizontal] at ha ⊢
  rcases aux _ hh with hc|hc
  · exact hc
  have hb := (v.west_at h' hc).1
  omega

end View
end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.paired_travel
#print axioms LangtonsAnt.FinitePassage.Pulse.travel
#print axioms LangtonsAnt.FinitePassage.Pulse.View.same_facing
