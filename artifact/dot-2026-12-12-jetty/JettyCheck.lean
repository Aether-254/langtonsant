import JettyMask

/-!
# Refute all forward runs within a discovery budget

At a marked position the next read is forced. At an unmarked position
accept both the ordinary branch and, when the budget is positive, a
first black encounter. A path hitting a computational edge other than
the actual west exit returns false; so does an unresolved timeout.
-/
namespace LangtonsAnt.Pigment.Jetty
set_option maxHeartbeats 800000
variable {s : State} {n q d seen ink c : Nat} {ps : List Point}

def check : Nat → Nat → Direction → Nat → Nat → Nat → Bool
  | 0,q,_,_,_,_ => q%20==0
  | n+1,q,u,seen,ink,c =>
    q%20==0 ||
      (decide (q%20<19) && decide (20≤q) &&
        (let w := seen ||| 2^q
         let a := turn (ink.testBit q) u
         let b := turn true u
         check n (hop q a) a w (ink ^^^ 2^q) c &&
           (c==0 || seen.testBit q ||
             check n (hop q b) b w ink (c-1))))

def Exit (s : State) (n : Nat) :=
  ∃ k≤n, (run s k).pos.1= -1

theorem west (z : s.pos=point q) (x : q%20=0) : Exit s n :=
  ⟨0,Nat.zero_le _,by rw [run_zero,z,point];simp [x]⟩

theorem earlier (a : Exit (step s) n) : Exit s (n+1) := by
  obtain ⟨j,l,h⟩ := a
  exact ⟨j+1,by omega,by rwa [←suffix]⟩

theorem sound (z : s.pos=point q) (e : Indexed s n seen ink ps)
    (l : ps.length≤c) (h : check n q s.dir seen ink c=true) : Exit s n := by
  induction n generalizing q s seen ink ps c with
  | zero =>
    rw [check,beq_iff_eq] at h
    exact west z h
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at h
    by_cases f : q%20=0
    · exact west z f
    obtain ⟨⟨x,y⟩,b,v⟩ := h.resolve_left f
    have a := e 0 (Nat.zero_lt_succ _) q (by omega) z
    apply earlier
    have m : (step s).pos=point (hop q (turn (s.board (point q)) s.dir)) := by
      simp only [step,z,motion (q:=q) (by omega) x y]
    rcases a with u|⟨u,w,r,j⟩
    · rw [u] at m
      apply ih m (e.normal z u) l
      change check n _ (turn (s.board s.pos) s.dir) _ _ _=true
      rw [z,u]
      exact b
    rw [u] at m
    have li := List.length_erase_of_mem j
    have sub : (ps.erase (point q)).length≤c-1 := by omega
    apply ih m (e.new z u w) sub
    change check n _ (turn (s.board s.pos) s.dir) _ _ _=true
    rw [z,u]
    have nz : c≠0 := by
      have a := List.length_pos_of_mem j
      omega
    exact v.resolve_left (by simp [nz,r])

#print axioms west
#print axioms earlier
#print axioms sound
end LangtonsAnt.Pigment.Jetty
