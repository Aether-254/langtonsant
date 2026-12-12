import RefinedClock
import PrefixClockCertificate

namespace LangtonsAnt.FrontClock.Prefix

open Refined

/-- All remaining columns can be attained before their individual
deadlines. The first hit suffices, but we need no chosen hit times. -/
private def Quick (X r : Int) (rate f count : Nat) (s : State) : Prop :=
  ∀ i, i < count → ∃ n, n + 2*(rate*(count-1-i)) < 2*f ∧
    (run s n).pos.1 = X + r + 1 + i

private theorem Quick.advance {X r x y Y : Int} {rate f count : Nat} {s : State}
    (h : Quick X r rate (f+1) (count+1) s)
    (hp : s.pos = (X+x,Y+y)) (hp' : (run s 1).pos.1 = X+x) (hx : x ≤ r) :
    Quick X r rate f (count+1) (run s 2) ∧
    Quick X (r+1) rate f count (run s 2) := by
  have move (i : Nat) (hi : i < count+1) :
      ∃ n, n + 2*(rate*(count-i)) < 2*f ∧
        (run (run s 2) n).pos.1 = X+r+1+i := by
    obtain ⟨n,hn,he⟩ := h i hi
    have hn' : 2 ≤ n := by
      cases n with
      | zero => rw [run_zero,hp] at he; omega
      | succ n =>
        cases n with
        | zero =>
          change (run s 1).pos.1 = _ at he
          omega
        | succ n => omega
    rw [show count+1-1=count by omega] at hn
    refine ⟨n-2,by omega,?_⟩
    rw [← run_add,show 2+(n-2)=n by omega,he]
  constructor
  · intro i hi
    exact move i hi
  · intro i hi
    obtain ⟨n,hn,he⟩ := move (i+1) (by omega)
    rw [show count-(i+1)=count-1-i by omega] at hn
    exact ⟨n,hn,by omega⟩

private theorem sound {X Y x y r : Int} {rate f count : Nat}
    {s : State} {v : View} {e : Bool}
    (hm : Matches X Y v s.board) (hp : s.pos = (X+x,Y+y)) (hd : s.dir = face e)
    (hx : x ≤ r) (hc : check rate f [] v x y e r count = true)
    (h : Quick X r rate f count s) : False := by
  induction f generalizing count s v x y e r with
  | zero =>
    rw [check,decide_eq_true_eq] at hc
    obtain ⟨_,hn,_⟩ := h 0 hc
    omega
  | succ f ih =>
    cases count with
    | zero => contradiction
    | succ count =>
      rw [check] at hc
      split at hc
      · rename_i hcut
        obtain ⟨n,hn,he⟩ := h 0 (by omega)
        rw [show count+1-1-0=count by omega] at hn
        have hb := hor_length s hd n
        rw [he,hp] at hb
        omega
      let c := s.board (X+x,Y+y)
      let j := y + dy e c
      let w := put v x y (!c)
      let b := flip s.board (X+x,Y+y)
      let d := b (X+x,Y+j)
      let a := east e c d
      let i := x+dx a
      let u := put w x j (!d)
      have hwm : Matches X Y w b := matches_flip hm rfl
      have h1 := use_read (b := c) (hm x y) hc
      have h2 : (if r < i then check rate f [] u i j a (r+1) count
          else check rate f [] u i j a r (count+1)) = true :=
        use_read (b := d) (hwm x j) h1
      obtain ⟨hpos,hpos',hdir',hboard'⟩ := two_steps (c := c) (d := d) hp hd rfl rfl
      have hm' : Matches X Y u (run s 2).board := by
        rw [hboard']
        exact matches_flip hwm rfl
      obtain ⟨hw,he⟩ := h.advance hp (congrArg Prod.fst hpos) hx
      split at h2
      · have hi : i ≤ r+1 := by
          unfold i dx
          split <;> omega
        exact ih hm' hpos' hdir' hi h2 he
      · have hi : i ≤ r := by omega
        exact ih hm' hpos' hdir' hi h2 hw

/-- Every certified quick-run exclusion forces at least one expensive
prefix. The conclusion also covers trajectories that never reach it. -/
theorem obstruction {rate count : Nat}
    (hc : check rate (rate*count) [] fresh 0 0 true 0 count = true)
    {s : State} (hs : FreshEast s) :
    ∃ k, 0 < k ∧ k ≤ count ∧
      ∀ n, (run s n).pos.1 = s.pos.1+k → 2*(rate*k) ≤ n := by
  apply Classical.byContradiction
  intro hn
  have h : Quick s.pos.1 0 rate (rate*count) count s := by
    intro i hi
    have hbad : ¬ (∀ n, (run s n).pos.1 = s.pos.1+(i+1:Nat) →
        2*(rate*(i+1)) ≤ n) := fun he => hn ⟨i+1,by omega,by omega,he⟩
    simp only [Classical.not_forall,Nat.not_le] at hbad
    obtain ⟨n,hx,ht⟩ := hbad
    have hm : rate*count = rate*(count-1-i)+rate*(i+1) := by
      rw [← Nat.mul_add,show count-1-i+(i+1)=count by omega]
    exact ⟨n,by omega,by omega⟩
  exact sound (x := 0) (y := 0) (e := true) (origin_fresh hs) (by simp)
    hs.1 (by decide) hc h

/-- Starting at any fresh arrival, one of the next five first hits
must cost at least twenty-two time units per new column on average. -/
theorem delayed_record {s : State} (hs : FreshEast s) :
    ∃ k : Nat, 0 < k ∧ k ≤ 5 ∧
      ∀ n, (run s n).pos.1 = s.pos.1+k → 22*k ≤ n := by
  obtain ⟨k,hk,hk',he⟩ := obstruction (rate := 11) (count := 5) safe hs
  exact ⟨k,hk,hk',fun n h => by have := he n h; omega⟩

/-- Restart at the delayed hit. For the last incomplete group of at most
four columns, the earlier 18-clock limits the additive loss. -/
theorem fresh_progress {s : State} (hs : FreshEast s) (n : Nat) :
    22*((run s n).pos.1-s.pos.1) ≤ (n:Int)+36 := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨k,hk,hk',he⟩ := delayed_record hs
    by_cases hn : (run s n).pos.1 < s.pos.1+k
    · have := Refined.fresh_progress hs n
      omega
    obtain ⟨t,ht,htn,hx,hf,_⟩ := fresh_hit (A := s.pos.1+k-1) (s := s)
      (n := n) (by omega) (fun p hp => hs.2 p (by omega)) (by omega)
    have hc := he t (by omega)
    have hr := ih (n-t) (by omega) hf
    rw [← run_add,show t+(n-t)=n by omega] at hr
    omega

theorem east_progress {s : State} {A : Int}
    (hstart : s.pos.1 ≤ A) (hwhite : ∀ p : Point, A < p.1 → s.board p = false)
    (n : Nat) : 22*((run s n).pos.1-A) ≤ (n:Int)+57 := by
  by_cases hn : (run s n).pos.1 ≤ A
  · omega
  obtain ⟨t,ht,htn,hx,hf,_⟩ := fresh_hit (n := n) hstart hwhite (by omega)
  have hp := fresh_progress hf (n-t)
  rw [← run_add,show t+(n-t)=n by omega] at hp
  omega

theorem finite_speed (s : State) (hf : FiniteSupport s.board) :
    ∃ R : Int, ∀ n, 22*((run s n).pos.1.natAbs : Int) ≤ 22*R + n + 57 ∧
      22*((run s n).pos.2.natAbs : Int) ≤ 22*R + n + 57 := by
  have bound (r : Direction) :
      ∃ A : Int, ∀ n, 22*((rotatePoint r (run s n).pos).1-A) ≤ (n:Int)+57 := by
    obtain ⟨A,ha,hw⟩ := finite_half_plane (finiteSupport_rotate hf r)
    refine ⟨A, fun n => ?_⟩
    have h := east_progress ha hw n
    rw [rotate_run] at h
    exact h
  obtain ⟨a,ha⟩ := bound .north
  obtain ⟨b,hb⟩ := bound .east
  obtain ⟨c,hc⟩ := bound .south
  obtain ⟨d,hd⟩ := bound .west
  refine ⟨max (max a b) (max c d), ?_⟩
  intro n
  have h1 := ha n
  have h2 := hb n
  have h3 := hc n
  have h4 := hd n
  simp only [rotatePoint] at h1 h2 h3 h4
  omega

/-- Even a subsequence with no direction or board matching cannot
advance faster than the bound. -/
theorem subsequence_bound {s : State} {T P : Nat} {x d : Int}
    (hf : FiniteSupport s.board)
    (h : ∀ k : Nat, x+(k:Int)*d ≤ (run s (T+k*P)).pos.1) : 22*d ≤ (P:Int) := by
  obtain ⟨A,ha,hw⟩ := finite_half_plane hf
  apply Classical.byContradiction; intro hn
  let k := ((T:Int)+57-22*(x-A)).toNat+1
  have hlt : (T:Int)+57-22*(x-A) < k := by unfold k; omega
  have hb := east_progress ha hw (T+k*P)
  rw [Int.natCast_add, Int.natCast_mul] at hb
  have he := Int.mul_le_mul_of_nonneg_left (show (P:Int)+1 ≤ 22*d by omega)
    (show 0 ≤ (k:Int) by omega)
  rw [Int.mul_add,Int.mul_one,← Int.mul_assoc, Int.mul_comm (k:Int) 22,Int.mul_assoc] at he
  have := h k
  omega

private theorem east_period {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    22*v.1 ≤ (P:Int) := by
  apply subsequence_bound (T := T) (x := (run s T).pos.1) hf
  intro k
  apply Int.le_of_eq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have he := congrArg Prod.fst (hh (T+k*P) (by omega)).1
    simp only at he
    rw [he,← ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]

/-- Every translating orbit from finite support pays at least twenty-two
steps per unit of the larger absolute coordinate of its drift. -/
theorem period_ge_twentyTwo_linf {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    22 * max v.1.natAbs v.2.natAbs ≤ P := by
  have h1 := east_period hf hh
  have h2 := east_period (finiteSupport_rotate hf .east) (hh.rotate .east)
  have h3 := east_period (finiteSupport_rotate hf .south) (hh.rotate .south)
  have h4 := east_period (finiteSupport_rotate hf .west) (hh.rotate .west)
  simp only [rotatePoint] at h2 h3 h4
  omega

end LangtonsAnt.FrontClock.Prefix
