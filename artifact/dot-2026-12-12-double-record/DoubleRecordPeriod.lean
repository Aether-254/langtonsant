import DoubleRecordSound
import DoubleRecordCertificate
import RefinedPeriod

/-!
# Lower bound on all finite-support translating periods

For east drift two, the first visits to columns X, X+1, X+2 at sufficiently
large X have two consecutive spacings summing to the period. Start at
whichever of the first two records has shorter spacing. Agreement in the
four columns immediately behind that record is deduced from finite support
and the translated *positions*, not assumed from a board-periodicity claim.
-/

namespace LangtonsAnt.FrontClock.Double

open Refined

private def phase (s : State) : Int := 2*s.pos.1 - (if s.dir.horizontal then 1 else 0)

private theorem phase_run (s : State) (n : Nat) :
    phase (run s n) % 4 = (phase s + (n:Int)) % 4 := by
  have h (q : State) : phase (step q) % 4 = (phase q + 1) % 4 := by
    cases hq : q.dir <;> cases hb : q.board q.pos <;>
      simp [phase,step,move,turn,Direction.horizontal,Direction.right,Direction.left,hq,hb] <;> omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_succ,h]
    omega

theorem period_mod_four {s : State} {T P : Nat} {v : Point}
    (hh : HighwayFrom s T P v) : (P:Int)%4 = (2*v.1)%4 := by
  have h := phase_run s (T+P)
  have h' := phase_run s T
  obtain ⟨hp,hd⟩ := hh T (by omega)
  unfold phase at h h'
  rw [hp,hd] at h
  dsimp only at h
  omega

private theorem right_bound (s : State) (n : Nat) :
    (run s n).pos.1 ≤ s.pos.1+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (run s (n+1)).pos = move (run s n).pos (run s (n+1)).dir := rfl
    rw [h]
    cases (run s (n+1)).dir <;> simp [move] <;> omega

private theorem locked {s : State} {T P n : Nat} {v p : Point}
    (hh : HighwayFrom s T P v) (hn : T ≤ n)
    (hw : (run s T).board p = (run s (T+P)).board (p.1+v.1,p.2+v.2)) :
    (run s n).board p = (run s (n+P)).board (p.1+v.1,p.2+v.2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact hw
  | succ k ih =>
    let n := T+k
    have hn : T ≤ n := by unfold n; omega
    rw [show T+(k+1)+P=n+P+1 by unfold n; omega]
    change flip (run s n).board (run s n).pos p =
      flip (run s (n+P)).board (run s (n+P)).pos _
    have he : ((p.1+v.1,p.2+v.2) = (run s (n+P)).pos) ↔ p = (run s n).pos := by
      rw [(hh n hn).1]
      simp [Prod.ext_iff]
    change (run s n).board p = (run s (n+P)).board (p.1+v.1,p.2+v.2) at ih
    simp only [flip,he,ih]

private structure AtColumn (s : State) (X : Int) (n : Nat) : Prop where
  hit : (run s n).pos.1 = X
  first : ∀ i, i < n → (run s i).pos.1 < X

private theorem AtColumn.before {s : State} {X Y : Int} {n m : Nat}
    (h : AtColumn s X n) (g : AtColumn s Y m) (hx : X < Y) : n < m := by
  have hr := h.hit
  have hs := g.hit
  by_cases hl : m < n
  · have := h.first m hl
    omega
  by_cases he : m = n
  · subst m; omega
  omega

private theorem AtColumn.shift {s : State} {X : Int} {n T P : Nat} {v : Point}
    (h : AtColumn s X n) (hh : HighwayFrom s T P v)
    (hd : 0 < v.1) (hb : s.pos.1+(T:Int)+P < X) :
    AtColumn s (X+v.1) (n+P) := by
  have hx := h.hit
  have ht : T ≤ n := by have := right_bound s n; omega
  constructor
  · rw [(hh n ht).1]; dsimp only; omega
  · intro i hi
    by_cases he : T+P ≤ i
    · have hh' := (hh (i-P) (by omega)).1
      rw [show i-P+P=i by omega] at hh'
      rw [hh']
      have := h.first (i-P) (by omega)
      dsimp only
      omega
    · have := right_bound s i
      omega

private theorem reach_column {s : State} {X : Int} {T P : Nat} {v : Point}
    (hh : HighwayFrom s T P v) (hd : 0 < v.1)
    (hs : s.pos.1 < X) (hw : ∀ p : Point, X ≤ p.1 → s.board p = false) :
    ∃ n, AtColumn s X n ∧ FreshEast (run s n) := by
  have repeats (k : Nat) :
      (run s (T+k*P)).pos.1 = (run s T).pos.1 + (k:Int)*v.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have he := congrArg Prod.fst (hh (T+k*P) (by omega)).1
      simp only at he
      rw [he,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]
  let k := (X - (run s T).pos.1).toNat
  have he : X-1 < (run s (T+k*P)).pos.1 := by
    rw [repeats]
    have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ v.1 by omega)
      (show 0 ≤ (k:Int) by omega)
    rw [Int.mul_one] at hm
    unfold k at *
    omega
  obtain ⟨n,_,_,hx,hf,hp⟩ :=
    fresh_hit (by omega) (fun p hp => hw p (by omega)) he
  exact ⟨n,⟨by omega,fun i hi => by have := hp i hi; omega⟩,hf⟩

/-- Find the shorter of two consecutive fresh spacings arbitrarily far
outside the initial support. -/
theorem extract {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v)
    (hd : v.1 = 2) (hy : v.2.natAbs ≤ 2) (B : Int) :
    ∃ n, T ≤ n ∧ B < (run s n).pos.1 ∧ Window (run s n) P := by
  obtain ⟨a,_,ha⟩ := finite_half_plane hf
  obtain ⟨b,_,hb⟩ := finite_half_plane (finiteSupport_run s hf T)
  obtain ⟨c,_,hc⟩ := finite_half_plane (finiteSupport_run s hf (T+P))
  let X := max B (max (max a b) (max c (s.pos.1+(T:Int)+P))) + 5
  have upper : B < X ∧ a < X ∧ b < X-4 ∧ c < X-4 ∧ s.pos.1+(T:Int)+P < X := by
    unfold X
    omega
  have high : 0 < v.1 := by omega
  obtain ⟨n,hn,hfn⟩ := reach_column (X := X) hh high (by omega) (fun p hp => ha p (by omega))
  obtain ⟨m,hm,hfm⟩ := reach_column (X := X+1) hh high (by omega)
    (fun p hp => ha p (by omega))
  have hr : AtColumn s (X+2) (n+P) := by
    have h := hn.shift hh high (by omega)
    rw [hd] at h
    exact h
  have hnm := hn.before hm (by omega)
  have hmn := hm.before hr (by omega)
  have build (i j : Nat) (Y : Int) (hi : AtColumn s Y i) (hfi : FreshEast (run s i))
      (hj : AtColumn s (Y+1) j) (hY : X ≤ Y) (hs : 2*(j-i) ≤ P) :
      T ≤ i ∧ B < (run s i).pos.1 ∧ Window (run s i) P := by
    have hit := hi.hit
    have hti : T ≤ i := by have := right_bound s i; omega
    have hstep := hi.shift hh high (by omega)
    rw [hd] at hstep
    have hpos := (hh i hti).1
    refine ⟨hti,by omega,hfi,⟨j-i,hs,?_⟩,?_,?_,?_,?_⟩
    · have hij := hi.before hj (by omega)
      rw [← run_add, show i+(j-i)=j by omega, hj.hit, hit]
    · intro k hk
      rw [← run_add,hit]
      exact hstep.first (i+k) (by omega)
    · rw [← run_add,hstep.hit,hit]
    · rw [← run_add,hpos]
      dsimp only
      omega
    · intro u w hu _
      rw [← run_add,hpos]
      let p : Point := ((run s i).pos.1+u,(run s i).pos.2+w)
      have hinit : (run s T).board p = (run s (T+P)).board (p.1+v.1,p.2+v.2) := by
        rw [hb p (by dsimp only [p]; omega),hc _ (by dsimp only [p]; omega)]
      have hkeep := locked hh hti hinit
      dsimp only [p] at hkeep ⊢
      rw [hkeep]
      congr 2 <;> omega
  by_cases hs : 2*(m-n) ≤ P
  · exact ⟨n,build n m X hn hfn hm (by omega) hs⟩
  · rw [show X+2=X+1+1 by omega] at hr
    exact ⟨m,build m (n+P) (X+1) hm hfm hr (by omega) (by omega)⟩

theorem east_two_period_bound {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v)
    (hd : v.1 = 2) (hy : v.2.natAbs ≤ 2) : 52 ≤ P := by
  obtain ⟨_,_,_,hw⟩ := extract hf hh hd hy 0
  have := sound safe hw
  have := period_mod_four hh
  omega

theorem two_period_bound {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v)
    (hd : max v.1.natAbs v.2.natAbs = 2) : 52 ≤ P := by
  have turn (r : Direction) (hx : (rotatePoint r v).1 = 2)
      (hy : (rotatePoint r v).2.natAbs ≤ 2) : 52 ≤ P :=
    east_two_period_bound (finiteSupport_rotate hf r) (hh.rotate r) hx hy
  have : v.1 = 2 ∨ v.1 = -2 ∨ v.2 = 2 ∨ v.2 = -2 := by omega
  rcases this with h | h | h | h
  · apply turn .north <;> simp only [rotatePoint] <;> omega
  · apply turn .south <;> simp only [rotatePoint] <;> omega
  · apply turn .east <;> simp only [rotatePoint] <;> omega
  · apply turn .west <;> simp only [rotatePoint] <;> omega

/-- A positive translating period from a finite initial board cannot be
less than 52. The statement does not assume standard or primitive drift. -/
theorem universal_period_bound {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P v) :
    52 ≤ P := by
  have := linf_ge_two hf hP hh
  have := period_ge_eighteen_linf hf hh
  by_cases h : max v.1.natAbs v.2.natAbs = 2
  · exact two_period_bound hf hh h
  · omega

theorem consistent_word_bound {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) :
    52 ≤ P := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact universal_period_bound hf h.period_pos hh

end LangtonsAnt.FrontClock.Double
