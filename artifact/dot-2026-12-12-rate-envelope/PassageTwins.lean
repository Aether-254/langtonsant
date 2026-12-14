import PassageScale

/-!
# The first two eastbound entries

At an observed cut of depth two the normalized key is [0,2z]. Its
singleton predecessor was held for at least four ticks and at least
4|z| ticks. These are exact constraints at every horizon, not only for
the final stack.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay Catalogue

private def tilt (u : State) : Int := if u.dir.horizontal then 0 else 1

private theorem vertical_clock (u : State) (n : Nat) :
    -((n:Int)+tilt (run u n)-tilt u) ≤ 2*((run u n).pos.2-u.pos.2) ∧
    2*((run u n).pos.2-u.pos.2) ≤ (n:Int)+tilt (run u n)-tilt u ∧
    ((run u n).pos.1+(run u n).pos.2+tilt (run u n))%2 =
      (u.pos.1+u.pos.2+tilt u)%2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht (v : State) :
        -(1+tilt (step v)-tilt v) ≤ 2*((step v).pos.2-v.pos.2) ∧
        2*((step v).pos.2-v.pos.2) ≤ 1+tilt (step v)-tilt v ∧
        ((step v).pos.1+(step v).pos.2+tilt (step v))%2 =
          (v.pos.1+v.pos.2+tilt v)%2 := by
      cases hd : v.dir <;> cases hc : v.board v.pos <;>
        simp [step,turn,tilt,move,Direction.horizontal,Direction.right,Direction.left,hd,hc] <;>
        omega
    have h := ht (run u n)
    rw [run_succ]
    omega

private theorem crossing_delay {s : State} {X : Int} {e f : Nat}
    (he : Crossing X s e) (hf : Crossing X s f) (hl : e<f) :
    4 ≤ f-e ∧ ∃ z : Int, height s e-height s f = 2*z ∧
      -(↑(f-e):Int) ≤ 4*z ∧ 4*z ≤ (↑(f-e):Int) := by
  obtain ⟨pe,de⟩ := crossing_pose he
  obtain ⟨pf,df⟩ := crossing_pose hf
  have h := vertical_clock (run s (e+1)) (f-e)
  rw [← run_add,show e+1+(f-e)=f+1 by omega] at h
  simp only [tilt,de,df,Direction.horizontal,ite_true,pe,pf] at h
  refine ⟨?_,(height s e-height s f)/2,by omega⟩
  have hback : (run s f).pos.1 < X := Int.lt_of_not_ge hf.1
  have hrest : (run s (e+2)).pos.1=X := by
    have hstep (u : State) (hd : u.dir=.east) : (step u).pos.1 = u.pos.1 := by
      cases hc : u.board u.pos <;> simp [step,hd,hc,move,turn,Direction.right,Direction.left]
    rw [run_succ s (e+1),hstep _ de,pe]
  have hneq : f ≠ e+3 := by
    intro heq
    have hflip (v : State) : (step v).dir.horizontal = !v.dir.horizontal := by
      cases hd : v.dir <;> cases hc : v.board v.pos <;>
        simp [step,turn,Direction.horizontal,Direction.left,Direction.right,hd,hc]
    have hdir : (run s (f+1)).dir.horizontal=false := by
      rw [heq,run_succ s (e+3),hflip,run_succ s (e+2),hflip,run_succ s (e+1),hflip,de]
      rfl
    rw [df] at hdir
    contradiction
  have h₁ : (run s (e+1)).pos.1=X := congrArg Prod.fst pe
  by_cases htwo : f=e+2
  · rw [htwo] at hback; omega
  by_cases hone : f=e+1
  · rw [hone] at hback; omega
  omega

/-- Time spent at depth one before the second push. -/
theorem twin_delay {s : State} {X a b : Int} {N : Nat}
    (h : stack X s N=[a,b]) :
    4 ≤ fee s X [[0]] N ∧ ∃ z : Int, b-a = 2*z ∧
      -(fee s X [[0]] N:Int) ≤ 4*z ∧ 4*z ≤ (fee s X [[0]] N:Int) := by
  induction N with
  | zero => simp [stack] at h
  | succ n ih =>
    rw [stack] at h
    split at h
    · next hf =>
      obtain ⟨ha,hb⟩ := List.cons.inj h
      obtain ⟨e,he,hc,heq⟩ := stack_height_mem (show b ∈ stack X s n by simp [hb])
      have hco : Crossing X s n := ⟨Int.not_le.mpr hf.1,hf.2⟩
      obtain ⟨hd,z,hz,hlo,hhi⟩ := crossing_delay hc hco he
      have hp : n+1-(e+1) ≤ fee s X [[0]] (n+1) := by
        refine fee_segment (by omega) ?_
        intro t ht ht'
        have h1 := stack_grows (Nat.zero_le e) (show e<t by omega) hc
        have h2 := stack_mono s X (show t≤n by omega)
        rw [hb] at h2
        obtain ⟨c,hc'⟩ := List.length_eq_one_iff.mp (show (stack X s t).length=1 by
          simp only [List.length_cons,List.length_nil] at h2
          omega)
        simp [shape,hc',normalized]
      exact ⟨by omega,z,by omega⟩
    · obtain ⟨hd,z,hz,hlo,hhi⟩ := ih h
      have hm := fee_mono s X [[0]] (show n≤n+1 by omega)
      exact ⟨by omega,z,by omega⟩

/-- Any two eastward entries at one cut are separated by at least four
ticks. Their height difference is even and its absolute value is at
most half the elapsed time; intervening entries are allowed. -/
theorem crossing_delay_bound {s : State} {X : Int} {e f : Nat}
    (he : Crossing X s e) (hf : Crossing X s f) (hl : e<f) :
    4 ≤ f-e ∧ ∃ z : Int, height s e-height s f = 2*z ∧
      -(↑(f-e):Int) ≤ 4*z ∧ 4*z ≤ (↑(f-e):Int) :=
  crossing_delay he hf hl

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.twin_delay
#print axioms LangtonsAnt.FinitePassage.crossing_delay_bound
