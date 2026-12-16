import JettyMask

/-!
# Discovery-budget reachability for a geometric event

The chart centres the launch at (10,10) to permit motions in all
four directions. The supplied event is evaluated on offsets relative
to this centre. A missing transition (including a grid edge) does
not count as success; the event must actually occur.
-/
namespace LangtonsAnt.Pigment.Plane
open Jetty
set_option maxHeartbeats 750000
variable {s : State} {n q seen ink c : Nat} {ps : List Point}
  {goal : Point → Bool}

def off (p : Point) : Point := (p.1-10,p.2-10)

def go (goal : Point → Bool) : Nat → Nat → Direction → Nat → Nat → Nat → Bool
  | 0,q,_,_,_,_ => goal (off (point q))
  | n+1,q,u,seen,ink,c =>
    goal (off (point q)) ||
      (decide (0<q%20) && decide (q%20<19) && decide (20≤q) &&
        (let w := seen ||| 2^q
         let a := turn (ink.testBit q) u
         let b := turn true u
         go goal n (hop q a) a w (ink ^^^ 2^q) c &&
           (c==0 || seen.testBit q ||
             go goal n (hop q b) b w ink (c-1))))

def Hit (goal : Point → Bool) (s : State) (n : Nat) :=
  ∃ k≤n, goal (off (run s k).pos)=true

theorem now (z : s.pos=point q) (x : goal (off (point q))=true) : Hit goal s n :=
  ⟨0,Nat.zero_le _,by rw [run_zero,z,x]⟩

theorem earlier (a : Hit goal (step s) n) : Hit goal s (n+1) := by
  obtain ⟨j,l,h⟩ := a
  exact ⟨j+1,by omega,by rwa [←suffix]⟩

theorem sound (z : s.pos=point q) (e : Indexed s n seen ink ps)
    (l : ps.length≤c) (h : go goal n q s.dir seen ink c=true) : Hit goal s n := by
  induction n generalizing q s seen ink ps c with
  | zero =>
    rw [go] at h
    exact now z h
  | succ n ih =>
    simp only [go,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with j|⟨⟨⟨f,x⟩,y⟩,b,v⟩
    · exact now z j
    have a := e 0 (Nat.zero_lt_succ _) q f z
    apply earlier
    have m : (step s).pos=point (hop q (turn (s.board (point q)) s.dir)) := by
      simp only [step,z,motion (q:=q) f x y]
    rcases a with u|⟨u,w,r,j⟩
    · rw [u] at m
      apply ih m (e.normal z u) l
      change go goal n _ (turn (s.board s.pos) s.dir) _ _ _=true
      rw [z,u]
      exact b
    rw [u] at m
    have li := List.length_erase_of_mem j
    have sub : (ps.erase (point q)).length≤c-1 := by omega
    apply ih m (e.new z u w) sub
    change go goal n _ (turn (s.board s.pos) s.dir) _ _ _=true
    rw [z,u]
    have nz : c≠0 := by
      have a := List.length_pos_of_mem j
      omega
    exact v.resolve_left (by simp [nz,r])

#print axioms now
#print axioms earlier
#print axioms sound
end LangtonsAnt.Pigment.Plane
