import FrontRetrace

/-!
# Exact accounting for westward detours

A westward step *starting left* of the newly reached column costs a
further four steps in addition to the front-attempt budget. Such a detour
is forced after every shallow crossing and on every white-ended one.
-/

namespace LangtonsAnt.FrontFlux

def detour (X : Int) (q : State) : Bool :=
  decide (q.pos.1 < X ∧ (step q).dir = .west)

def detours (s : State) (n : Nat) (X : Int) : Nat :=
  (List.range n).countP (fun i => detour X (run s i))

private theorem detours_succ (s : State) (n : Nat) (X : Int) :
    detours s (n+1) X = detours s n X + if detour X (run s n) then 1 else 0 := by
  simp [detours,List.range_succ,List.countP_append]

private theorem attempts_succ (s : State) (n : Nat) (X : Int) :
    attempts s (n+1) X = attempts s n X + if attempt X (run s n) then 1 else 0 := by
  simp [attempts,hits,List.range_succ,List.countP_append]

private def potential (X : Int) (q : State) : Int :=
  2*(X-q.pos.1) + if q.dir.horizontal then 1 else if q.pos.1 = X then 4 else 0

private theorem pay {X : Int} {q : State} (hx : q.pos.1 ≤ X)
    (hd : q.pos.1 = X → q.dir ≠ .west) (hn : (step q).pos.1 ≤ X) :
    4*((if attempt X q then 1 else 0 : Int) + if detour X q then 1 else 0) =
      1 + potential X (step q) - potential X q := by
  cases ha : q.dir <;> cases hc : q.board q.pos <;>
    simp [attempt,detour,potential,step,turn,move,Direction.horizontal,
      Direction.right,Direction.left,ha,hc] at hd hn ⊢ <;>
    repeat' first | split | omega

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

private theorem tally (h : Crossing s n X Y) {k : Nat} (hk : k < n) :
    4*((attempts s k X:Int)+detours s k X) = (k:Int)+potential X (run s k)-1 := by
  induction k with
  | zero => simp [attempts,hits,detours,potential,h.start,h.facing,Direction.horizontal]
  | succ k ih =>
    have hd : (run s k).pos.1 = X → (run s k).dir ≠ .west := by
      intro hx he
      cases k with
      | zero => simp [h.facing] at he
      | succ i =>
        have hm : (move (run s i).pos (run s (i+1)).dir).1 = X := hx
        rw [he] at hm
        simp [move] at hm
        have := h.first i (by omega)
        omega
    have ht := pay (h.first k (by omega)) hd (h.first (k+1) hk)
    have hi := ih (by omega)
    rw [attempts_succ,detours_succ,run_succ]
    cases ha : attempt X (run s k) <;> cases hc : detour X (run s k) <;>
      simp [ha,hc] at ht ⊢ <;> omega

/-- Exact duration: every approach and every extra west step
contributes four, except the final departure saves two. -/
theorem duration_eq (h : Crossing s n X Y) :
    4*(attempts s n X + detours s n X) = n+2 := by
  cases n with
  | zero => have := h.duration; omega
  | succ n =>
    have hh := h.tally (k := n) (by omega)
    have he := h.arrival
    have hm : move (run s n).pos (run s (n+1)).dir = (X+1,Y) := h.arrive
    rw [he] at hm
    simp [move] at hm
    have hv : (run s n).dir.horizontal = false := by
      change turn ((run s n).board (run s n).pos) (run s n).dir = .east at he
      cases hd : (run s n).dir <;> cases hc : (run s n).board (run s n).pos <;>
        simp [turn,Direction.right,Direction.left,Direction.horizontal,hd,hc] at he ⊢
    have hx : (run s n).pos.1 = X := by omega
    have ha : attempt X (run s n) = false := by
      have hn : (run s n).dir ≠ .east := by intro hq; rw [hq] at hv; contradiction
      simp [attempt,hn]
    have hb : detour X (run s n) = false := by simp [detour,hx]
    rw [attempts_succ,detours_succ,ha,hb]
    simp [potential,hx,hv] at hh
    simp
    omega

private theorem before_bound (h : Crossing s n X Y) (k : Nat) :
    X-1-(detours s k X:Int) ≤ (run s k).pos.1 := by
  induction k with
  | zero => simp [detours,h.start]; omega
  | succ k ih =>
    have hm : (run s (k+1)).pos = move (run s k).pos (step (run s k)).dir := rfl
    rw [hm,detours_succ]
    unfold detour
    cases (step (run s k)).dir <;> simp [move] <;> repeat' first | split | omega

theorem depth_bound (h : Crossing s n X Y) (k : Nat) (hk : k ≤ n) :
    X-1-(detours s n X:Int) ≤ (run s k).pos.1 := by
  have ha := h.before_bound k
  have hm : detours s k X ≤ detours s n X := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear h hk
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      rw [← Nat.add_assoc,detours_succ]
      omega
  omega

theorem no_detours_iff (h : Crossing s n X Y) :
    detours s n X = 0 ↔ ∀ i, i < n → X-1 ≤ (run s i).pos.1 := by
  constructor
  · intro hd i hi
    have := h.depth_bound i (by omega)
    omega
  · intro hl
    have := h.shallow_attempts hl
    have := h.duration_eq
    omega

theorem white_duration (h : Crossing s n X Y) (hb : (run s n).board (X,Y) = false) :
    18 ≤ n := by
  have hd : detours s n X ≠ 0 := by
    intro he
    obtain ⟨_,_,_,hc⟩ := h.shallow (h.no_detours_iff.mp he)
    have := (hc Y).mpr (Or.inl rfl)
    rw [hb] at this
    contradiction
  have := h.white_attempts hb
  have := h.duration_eq
  omega

theorem moment_depth_bound (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows)
    {k : Nat} (hk : k ≤ n) :
    4*(residue (run s n).board X Y (fun y => y-Y) rows +
      (X-1-(run s k).pos.1)) ≤ (n:Int)+2 := by
  rw [h.moment hn hc]
  have := h.duration_eq
  have := h.depth_bound k hk
  omega

private theorem kick {q : State} (hp : q.pos = (X+1,Y)) (hd : q.dir = .east)
    (hw : ∀ y, q.board (X+1,y) = false)
    (h0 : q.board (X,Y) = true) (h1 : q.board (X,Y-1) = false) :
    (run q 4).pos = (X-1,Y) ∧ (run q 4).dir = .west := by
  have hx : X ≠ X+1 := by omega
  have hy : Y-1 ≠ Y := by omega
  simp [run,step,flip,turn,Direction.right,Direction.left,move,hp,hd,hw,hx,hy,Ne.symm hy,h0,h1]

/-- A shallow crossing forces a westward kick back across both columns
in four steps, provided only that the next column is also initially white. -/
theorem knockback (h : Crossing s n X Y) (hd : detours s n X = 0)
    (hw : ∀ y, (run s n).board (X+1,y) = false) :
    (run s (n+4)).pos = (X-1,Y) ∧ (run s (n+4)).dir = .west := by
  obtain ⟨d,_,_,hc⟩ := h.shallow (h.no_detours_iff.mp hd)
  rw [run_add]
  apply kick h.arrive h.arrival hw ((hc Y).mpr (Or.inl rfl))
  cases hb : (run s n).board (X,Y-1)
  · rfl
  · have := (hc _).mp hb
    omega

theorem detour_pair (h : Crossing s n X Y) {m : Nat} {Z : Int}
    (g : Crossing (run s n) m (X+1) Z) :
    1 ≤ detours s n X + detours (run s n) m (X+1) := by
  by_cases hd : detours s n X = 0
  · have hk := (h.knockback hd g.white).1
    rw [run_add] at hk
    have ht := g.depth_bound 4 (by have := g.duration; omega)
    rw [hk] at ht
    omega
  · omega

theorem two_gap_cost (h : Crossing s n X Y) {m : Nat} {Z : Int}
    (g : Crossing (run s n) m (X+1) Z) :
    4*(attempts s n X + attempts (run s n) m (X+1)) ≤ n+m := by
  have := h.detour_pair g
  have := h.duration_eq
  have := g.duration_eq
  omega

end Crossing
end LangtonsAnt.FrontFlux
