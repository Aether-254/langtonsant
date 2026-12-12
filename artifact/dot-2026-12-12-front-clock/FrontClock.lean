import FrontClockCertificate

namespace LangtonsAnt.FrontClock

/-- Coordinates in the view are relative to a fixed anchor, not the moving ant. -/
def Matches (X Y : Int) (v : View) (b : Board) : Prop :=
  ∀ x y c, v x y = some c → b (X+x,Y+y) = c

private theorem matches_flip {X Y x y : Int} {v : View} {b : Board} {c : Bool}
    (h : Matches X Y v b) (hc : b (X+x,Y+y) = c) :
    Matches X Y (put v x y (!c)) (flip b (X+x,Y+y)) := by
  intro i j d hd
  by_cases he : i = x ∧ j = y
  · obtain ⟨rfl,rfl⟩ := he
    simp only [put, and_self, ↓reduceIte, Option.some.injEq] at hd
    rw [flip_same, hc, hd]
  · have hn : (X+i,Y+j) ≠ (X+x,Y+y) := by
      intro eq
      simp only [Prod.mk.injEq] at eq
      omega
    rw [flip_other _ hn]
    exact h i j d (by simpa only [put, ite_eq_right he] using hd)

private theorem use_read {v : Option Bool} {b : Bool} {k : Bool → List Bool → Bool}
    (h : ∀ c, v = some c → b = c) (hb : branch v [] k = true) :
    k b [] = true := by
  cases v with
  | none =>
    change (k false [] && k true []) = true at hb
    rw [Bool.and_eq_true] at hb
    cases b
    · exact hb.1
    · exact hb.2
  | some c =>
    rw [h c rfl]
    exact hb

theorem credit_le (s : State) : credit s ≤ 8 := by
  unfold credit
  dsimp only
  split
  · split
    · omega
    · split <;> omega
  · omega

private theorem low_le {X Y x y : Int} {s : State} {v : View}
    (h : Matches X Y v s.board) (hp : s.pos = (X+x,Y+y)) :
    low v x y ≤ credit s := by
  unfold low
  split
  · rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨hm,hc⟩,hp'⟩ := he
    have f (i j : Int) (c : Bool) (ha : v (x-i) (y+j) = some c) :
        s.board (X+x-i,Y+y+j) = c := by
      rw [show X+x-i = X+(x-i) by omega, show Y+y+j = Y+(y+j) by omega]
      exact h _ _ _ ha
    have h1 : s.board (X+x-1,Y+y-1) = false := by
      rw [show Y+y-1 = Y+y+(-1) by omega]
      exact f 1 (-1) false (by rw [show y + (-1) = y-1 by omega]; exact hm)
    have h2 : s.board (X+x-1,Y+y) = true := by simpa using f 1 0 true (by simpa using hc)
    have h3 := f 1 1 false hp'
    unfold credit
    simp only [hp,h1,h2,h3,Bool.not_false,Bool.and_self,↓reduceIte]
    split
    · rename_i hx
      have hb : s.board (X+x-2,Y+y) = true := by
        simpa using f 2 0 true (by simpa using (beq_iff_eq.mp hx))
      rw [hb]; simp
    · split
      · rename_i hu
        have h4 := f 1 2 false (beq_iff_eq.mp hu)
        rw [h4]
        split
        · rename_i hs
          have hb : s.board (X+x-2,Y+y) = false := by
            simpa using f 2 0 false (by simpa using (beq_iff_eq.mp hs))
          rw [hb]; simp
        · split <;> simp
      · exact Nat.zero_le _
  · exact Nat.zero_le _

def face (e : Bool) : Direction := if e then .east else .west

private theorem two_steps {s : State} {X Y x y : Int} {e c d : Bool}
    (hp : s.pos = (X+x,Y+y)) (hd : s.dir = face e)
    (hc : s.board (X+x,Y+y) = c)
    (hb : (flip s.board (X+x,Y+y)) (X+x,Y+(y+dy e c)) = d) :
    let z := y + dy e c
    let r := east e c d
    (run s 1).pos = (X+x,Y+z) ∧
    (run s 2).pos = (X+(x+dx r),Y+z) ∧
    (run s 2).dir = face r ∧
    (run s 2).board = flip (flip s.board (X+x,Y+y)) (X+x,Y+z) := by
  have h1 : (run s 1).pos = (X+x,Y+(y+dy e c)) := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,hc]
    cases e <;> cases c <;>
      simp [face,turn,Direction.right,Direction.left,move,dy] <;> omega
  have h2 : (run s 2).dir = face (east e c d) := by
    change turn ((run s 1).board (run s 1).pos) (run s 1).dir = _
    rw [h1]
    change turn ((flip s.board s.pos) _) (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,hc,hb]
    cases e <;> cases c <;> cases d <;> rfl
  refine ⟨h1,?_,h2,?_⟩
  · change move (run s 1).pos (run s 2).dir = _
    rw [h1,h2]
    cases east e c d <;> simp [face,dx,move] <;> omega
  · change flip (flip s.board s.pos) (run s 1).pos = _
    rw [hp,h1]

private def ax (s : State) : Int := if s.dir.horizontal then 1 else 0

private theorem hor_length (s : State) {e : Bool} (hd : s.dir = face e) (n : Nat) :
    2 * ((run s n).pos.1 - s.pos.1) ≤ (n:Int) := by
  have h (q : State) :
      2 * ((step q).pos.1 - q.pos.1) ≤ 1 + ax (step q) - ax q := by
    cases hq : q.dir <;> cases hb : q.board q.pos <;>
      simp [ax,step,move,turn,Direction.horizontal,Direction.right,Direction.left,hq,hb] <;> omega
  have h' : 2 * ((run s n).pos.1 - s.pos.1) ≤ (n:Int) + ax (run s n) - ax s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [run_succ]
      have := h (run s n)
      omega
  have h1 : ax s = 1 := by unfold ax; rw [hd]; cases e <;> rfl
  have h2 : ax (run s n) ≤ 1 := by unfold ax; split <;> omega
  omega

/-- Soundness of the symbolic tree on the concrete unbounded board. -/
theorem sound {X Y : Int} {f : Nat} {v : View} {s : State} {x y : Int} {e : Bool}
    {n : Nat} (hm : Matches X Y v s.board)
    (hp : s.pos = (X+x,Y+y)) (hd : s.dir = face e)
    (hc : check f [] v x y e = true)
    (hreach : X < (run s n).pos.1)
    (hfirst : ∀ j, j < n → (run s j).pos.1 ≤ X) :
    2*f ≤ n + 2*credit (run s n) := by
  induction f generalizing v s x y e n with
  | zero => omega
  | succ f ih =>
    rw [check] at hc
    by_cases he : 0 < x
    · rw [ite_eq_left he, decide_eq_true_eq] at hc
      have hn : n = 0 := by
        by_cases h0 : n = 0
        · exact h0
        have h := hfirst 0 (by omega)
        rw [run_zero,hp] at h
        omega
      rw [hn,run_zero]
      have := low_le hm hp
      omega
    rw [ite_eq_right he] at hc
    by_cases hcut : x+(f:Int) ≤ 0
    · have hg := hor_length s hd n
      rw [hp] at hg
      omega
    rw [ite_eq_right hcut] at hc
    let c := s.board (X+x,Y+y)
    let z := y + dy e c
    let w := put v x y (!c)
    let b := flip s.board (X+x,Y+y)
    let d := b (X+x,Y+z)
    let r := east e c d
    have hwm : Matches X Y w b := matches_flip hm rfl
    have h1 := use_read (b := c) (hm x y) hc
    have h2 : check f [] (put w x z (!d)) (x+dx r) z r = true :=
      use_read (b := d) (hwm x z) h1
    obtain ⟨hpos,hpos',hdir',hboard'⟩ := two_steps (c := c) (d := d) hp hd rfl rfl
    have hn : 2 ≤ n := by
      cases n with
      | zero => rw [run_zero,hp] at hreach; omega
      | succ m =>
        cases m with
        | zero => rw [hpos] at hreach; omega
        | succ m => omega
    have hm' : Matches X Y (put w x z (!d)) (run s 2).board := by
      rw [hboard']
      exact matches_flip hwm rfl
    have hrun : run (run s 2) (n-2) = run s n := by
      rw [← run_add, show 2+(n-2) = n by omega]
    have hl := ih (n := n-2) hm' hpos' hdir' h2 (by rw [hrun]; exact hreach)
      (by intro j hj; rw [← run_add]; apply hfirst; omega)
    rw [hrun] at hl
    omega

def FreshEast (s : State) : Prop :=
  s.dir = .east ∧ ∀ p : Point, s.pos.1 ≤ p.1 → s.board p = false

private theorem origin_fresh {s : State} (h : FreshEast s) :
    Matches s.pos.1 s.pos.2 fresh s.board := by
  intro x y c hc
  unfold fresh at hc
  split at hc
  · have he : c = false := (Option.some.inj hc).symm
    rw [he]
    exact h.2 _ (by omega)
  · contradiction

private theorem matches_put {X Y x y : Int} {v : View} {b : Board} {c : Bool}
    (h : Matches X Y v b) (hc : b (X+x,Y+y) = c) :
    Matches X Y (put v x y c) b := by
  intro i j d hd
  unfold put at hd
  split at hd
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    exact hc.trans (Option.some.inj hd)
  · exact h _ _ _ hd

private theorem left_shape {s : State} (h : FreshEast s) (hg : 0 < credit s) :
    Matches s.pos.1 s.pos.2
      (put (put (put fresh (-1) (-1) false) (-1) 0 true) (-1) 1 false) s.board := by
  unfold credit at hg
  dsimp only at hg
  split at hg
  · rename_i he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
    have e1 : s.pos.1 + (-1) = s.pos.1-1 := by omega
    have e2 : s.pos.2 + (-1) = s.pos.2-1 := by omega
    apply matches_put
    · apply matches_put
      · apply matches_put (origin_fresh h)
        rw [e1,e2]; exact he.1.1
      · rw [e1,Int.add_zero]; exact he.1.2
    · rw [e1]; exact he.2
  · omega

private theorem origin_five {s : State} (h : FreshEast s) (hg : credit s = 5) :
    Matches s.pos.1 s.pos.2 five s.board := by
  apply matches_put (left_shape h (by omega))
  rw [show s.pos.1 + (-2) = s.pos.1-2 by omega,Int.add_zero]
  unfold credit at hg
  dsimp only at hg
  split at hg
  · split at hg
    · assumption
    · split at hg <;> omega
  · omega

private theorem origin_eight {s : State} (h : FreshEast s) (hg : credit s = 8) :
    Matches s.pos.1 s.pos.2 eight s.board := by
  have hh := left_shape h (by omega)
  have h0 : s.board (s.pos.1-2,s.pos.2) = false ∧ s.board (s.pos.1-1,s.pos.2+2) = false := by
    unfold credit at hg
    dsimp only at hg
    split at hg
    · split at hg
      · omega
      · split at hg
        · omega
        · simp_all only [Bool.not_eq_true, and_self]
    · omega
  have he : ∀ (v : View) (x y : Int), put (put v x y true) x y false = put v x y false := by
    intro v x y
    funext i j
    unfold put
    split <;> rfl
  unfold eight five
  rw [he]
  apply matches_put
  · apply matches_put hh
    rw [show s.pos.1 + (-2) = s.pos.1-2 by omega,Int.add_zero]
    exact h0.1
  · rw [show s.pos.1 + (-1) = s.pos.1-1 by omega]
    exact h0.2

/-- Amortized first-record spacing: the real delay plus the change in
a bounded, local five-bit potential is at least sixteen steps. -/
theorem record_spacing {s : State} {n : Nat}
    (h : FreshEast s) (hreach : s.pos.1 < (run s n).pos.1)
    (hfirst : ∀ j, j < n → (run s j).pos.1 ≤ s.pos.1) :
    16 + 2*credit s ≤ n + 2*credit (run s n) := by
  have types : credit s = 0 ∨ credit s = 5 ∨ credit s = 8 := by
    unfold credit; dsimp only
    split
    · split
      · omega
      · split <;> omega
    · omega
  have hp : s.pos = (s.pos.1+0,s.pos.2+0) := by simp
  rcases types with hc | hc | hc
  · have := sound (e := true) (origin_fresh h) hp h.1 safe_fresh hreach hfirst
    omega
  · have := sound (e := true) (origin_five h hc) hp h.1 safe_five hreach hfirst
    omega
  · have := sound (e := true) (origin_eight h hc) hp h.1 safe_eight hreach hfirst
    omega

private theorem first_hit {s : State} {A : Int} {n : Nat}
    (h : A < (run s n).pos.1) :
    ∃ t, t ≤ n ∧ A < (run s t).pos.1 ∧ ∀ j, j < t → (run s j).pos.1 ≤ A := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : ∀ j, j < n → (run s j).pos.1 ≤ A
    · exact ⟨n,by omega,h,hn⟩
    simp only [Classical.not_forall,Int.not_le] at hn
    obtain ⟨j,hj,hx⟩ := hn
    obtain ⟨t,ht,ha,hf⟩ := ih j hj hx
    exact ⟨t,by omega,ha,hf⟩

/-- A first crossing of an initially all-white eastern half-plane arrives
eastward at its first column with the whole half-plane still white. -/
theorem fresh_hit {s : State} {A : Int} {n : Nat}
    (hstart : s.pos.1 ≤ A) (hwhite : ∀ p : Point, A < p.1 → s.board p = false)
    (h : A < (run s n).pos.1) :
    ∃ t, 0 < t ∧ t ≤ n ∧ (run s t).pos.1 = A+1 ∧ FreshEast (run s t) ∧
      ∀ j, j < t → (run s j).pos.1 ≤ A := by
  obtain ⟨t,ht,ha,hf⟩ := first_hit h
  have hkeep : ∀ p : Point, A < p.1 → (run s t).board p = false := by
    clear ht ha
    intro p hp
    induction t with
    | zero => exact hwhite p hp
    | succ k ih =>
      have hne : p ≠ (run s k).pos := by
        have he := hf k (by omega)
        intro eq
        rw [← eq] at he
        omega
      change flip (run s k).board (run s k).pos p = false
      rw [flip_other _ hne]
      exact ih (fun j hj => hf j (by omega))
  cases t with
  | zero => rw [run_zero] at ha; omega
  | succ t =>
    have hpre := hf t (by omega)
    have hx : (run s (t+1)).pos.1 = A+1 ∧ (run s (t+1)).dir = .east := by
      have he : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
      rw [he] at ha ⊢
      cases hd : (run s (t+1)).dir <;> rw [hd] at ha <;> simp [move] at ha ⊢ <;> omega
    exact ⟨t+1,by omega,ht,hx.1,⟨hx.2,fun p hp => hkeep p (by omega)⟩,hf⟩

/-- The clock telescopes across any number of fresh columns, regardless
of the length or depth of the excursions to the west. -/
theorem fresh_progress {s : State} (h : FreshEast s) (n : Nat) :
    16*((run s n).pos.1-s.pos.1) + 2*(credit s:Int) ≤ (n:Int) + 16 := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : (run s n).pos.1 ≤ s.pos.1
    · have := credit_le s
      omega
    obtain ⟨t,ht,htn,hx,hf,hfirst⟩ := fresh_hit (A := s.pos.1) (s := s)
      (n := n) (by omega) (fun p hp => h.2 p (by omega)) (by omega)
    have hs := record_spacing h (n := t) (by omega) hfirst
    have hp := ih (n-t) (by omega) hf
    rw [← run_add, show t+(n-t)=n by omega] at hp
    omega

/-- The eastern reach grows by at most one column per sixteen steps,
up to a fixed two-column startup allowance. Requires only a white
eastern half-plane, not finite initial support. -/
theorem east_progress {s : State} {A : Int}
    (hstart : s.pos.1 ≤ A) (hwhite : ∀ p : Point, A < p.1 → s.board p = false)
    (n : Nat) : 16*((run s n).pos.1-A) ≤ (n:Int)+31 := by
  by_cases hn : (run s n).pos.1 ≤ A
  · omega
  obtain ⟨t,ht,htn,hx,hf,_⟩ := fresh_hit (n := n) hstart hwhite (by omega)
  have hp := fresh_progress hf (n-t)
  rw [← run_add,show t+(n-t)=n by omega] at hp
  omega

private theorem finite_half_plane {s : State} (hf : FiniteSupport s.board) :
    ∃ A : Int, s.pos.1 ≤ A ∧ ∀ p : Point, A < p.1 → s.board p = false := by
  obtain ⟨cells,hc⟩ := hf
  let L := s.pos.1 :: cells.map Prod.fst
  have hne : L ≠ [] := by simp [L]
  refine ⟨L.max hne, List.le_max_of_mem (by simp [L]), ?_⟩
  intro p hp
  cases he : s.board p
  · rfl
  · have : p.1 ≤ L.max hne := List.le_max_of_mem
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hc p he,rfl⟩))
    omega

theorem finite_speed (s : State) (hf : FiniteSupport s.board) :
    ∃ R : Int, ∀ n, 16*((run s n).pos.1.natAbs : Int) ≤ 16*R + n + 31 ∧
      16*((run s n).pos.2.natAbs : Int) ≤ 16*R + n + 31 := by
  have bound (r : Direction) :
      ∃ A : Int, ∀ n, 16*((rotatePoint r (run s n).pos).1-A) ≤ (n:Int)+31 := by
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

private theorem east_period {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    16*v.1 ≤ (P:Int) := by
  obtain ⟨A,ha,hw⟩ := finite_half_plane hf
  have repeats (k : Nat) :
      (run s (T+k*P)).pos.1 = (run s T).pos.1 + (k:Int)*v.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have he := congrArg Prod.fst (hh (T+k*P) (by omega)).1
      simp only at he
      rw [he,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]
  apply Classical.byContradiction; intro hn
  let k := ((T:Int)+31-16*((run s T).pos.1-A)).toNat+1
  have hlt : (T:Int)+31-16*((run s T).pos.1-A) < k := by unfold k; omega
  have hb := east_progress ha hw (T+k*P)
  rw [Int.natCast_add, Int.natCast_mul, repeats] at hb
  have he := Int.mul_le_mul_of_nonneg_left (show (P:Int)+1 ≤ 16*v.1 by omega)
    (show 0 ≤ (k:Int) by omega)
  rw [Int.mul_add,Int.mul_one,← Int.mul_assoc, Int.mul_comm (k:Int) 16,Int.mul_assoc] at he
  omega

/-- Every finite-support translating orbit pays at least sixteen time units
per unit of the larger absolute coordinate of its drift, axial or oblique. -/
theorem period_ge_sixteen_linf {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hh : HighwayFrom s T P v) :
    16 * max v.1.natAbs v.2.natAbs ≤ P := by
  have h1 := east_period hf hh
  have h2 := east_period (finiteSupport_rotate hf .east) (hh.rotate .east)
  have h3 := east_period (finiteSupport_rotate hf .south) (hh.rotate .south)
  have h4 := east_period (finiteSupport_rotate hf .west) (hh.rotate .west)
  simp only [rotatePoint] at h2 h3 h4
  omega

end LangtonsAnt.FrontClock
