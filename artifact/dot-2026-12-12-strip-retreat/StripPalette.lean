import StripPair
import FrontFlux

/-!
# Exit palette of a three-column excursion

At the first east crossing of a fresh column, suppose the ant has
never retreated more than two columns west of this frontier. The
three cells at heights Y-1, Y, Y+1 on the old frontier contain
exactly one black cell: either at Y or at Y+1.

All time bounds below refer to a compressed finite tile, not to the
ant's actual travel time. Periodic compressed walks are checked too.
-/

namespace LangtonsAnt.StripTile

private def mark : List Bool → Nat → Nat
  | [], k => k
  | i::l, k => mark l (if i then min 3 (k+1) else 3)

private theorem mark_append (l r : List Bool) (k : Nat) :
    mark (l ++ r) k = mark r (mark l k) := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,mark,ih]

private theorem mark_max (l : List Bool) : mark l 3 = 3 := by
  induction l with
  | nil => rfl
  | cons i l ih => cases i <;> exact ih

private theorem mark_two {l : List Bool} (h : mark l 0 = 2) : l = [true,true] := by
  cases l with
  | nil => contradiction
  | cons i l =>
    cases i with
    | false =>
      change mark l 3 = 2 at h
      rw [mark_max] at h
      contradiction
    | true =>
      cases l with
      | nil => contradiction
      | cons j r =>
        cases j with
        | false =>
          change mark r 3 = 2 at h
          rw [mark_max] at h
          contradiction
        | true =>
          cases r with
          | nil => rfl
          | cons k r =>
            have he : mark r 3 = 2 := by cases k <;> exact h
            rw [mark_max] at he
            contradiction

private structure Scan where
  t : Tile
  v : Bool
  k : Nat
  deriving DecidableEq, Repr

private def tick (w : Scan) : Scan :=
  let t := w.t
  if t.x < -2 ∨ 0 < t.x then w
  else if t.y < -1 then ⟨lowIn t,w.v,w.k⟩
  else if 1 < t.y then
    if w.v = true ∧ t.x = 0 then w else ⟨highIn 1 (-1) t,false,w.k⟩
  else ⟨play 1 t,w.v,mark (tickDrop 1 t) w.k⟩

private def walk (w : Scan) : Nat → Scan
  | 0 => w
  | n+1 => tick (walk w n)

private theorem walk_add (w : Scan) (n k : Nat) :
    walk w (n+k) = walk (walk w n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,walk,walk,ih]

private theorem walk_fixed {w : Scan} (h : tick w = w) (n : Nat) : walk w n = w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,h]

private theorem Trace.reaches {t z : Tile} {a b : List Bool} {v : Bool}
    (h : Trace 1 v t z a b) (k : Nat) :
    ∃ n u, walk ⟨t,v,k⟩ n = ⟨z,u,mark b k⟩ := by
  induction h generalizing k with
  | done => exact ⟨0,_,rfl⟩
  | @active v t z a b hx hy ht ih =>
    obtain ⟨n,u,hn⟩ := ih (mark (tickDrop 1 t) k)
    refine ⟨1+n,u,?_⟩
    have he : tick ⟨t,v,k⟩ = ⟨play 1 t,v,mark (tickDrop 1 t) k⟩ := by
      simp only [tick]
      split <;> first | omega | skip
      split <;> first | omega | skip
      split <;> first | omega | rfl
    rw [walk_add,walk,walk,he,hn,mark_append]
  | @under v t z a b hx hy ht ih =>
    obtain ⟨n,u,hn⟩ := ih k
    refine ⟨1+n,u,?_⟩
    have he : tick ⟨t,v,k⟩ = ⟨lowIn t,v,k⟩ := by
      simp only [tick,ite_eq_right (show ¬ (t.x < -2 ∨ 0 < t.x) by omega),ite_eq_left hy]
    rw [walk_add,walk,walk,he,hn]
  | @above v t z a b x hx hy hv hc ht ih =>
    obtain ⟨n,u,hn⟩ := ih k
    refine ⟨1+n,u,?_⟩
    have he : tick ⟨t,v,k⟩ = ⟨highIn 1 x t,false,k⟩ := by
      have hh : ¬ (v = true ∧ t.x = 0) := fun hp => hv hp.1 hp.2
      simp only [tick,ite_eq_right (show ¬ (t.x < -2 ∨ 0 < t.x) by omega),
        ite_eq_right (show ¬ t.y < -1 by omega),ite_eq_left hy,ite_eq_right hh,hc rfl]
    rw [walk_add,walk,walk,he,hn]

private def palette (t : Tile) : Bool :=
  (!color 1 t 0 (-1)) && (color 1 t 0 0 ^^ color 1 t 0 1)

private def checked (w : Scan) : Bool :=
  let q := walk w 38
  decide (walk q 14 = q) &&
    (if q.t.x = 1 ∧ q.t.y = 0 then (q.k == 2 || palette q.t) else true)

private theorem finish {w z : Scan} {n : Nat} (hc : checked w = true)
    (hw : walk w n = z) (hx : z.t.x = 1) (hy : z.t.y = 0) :
    z.k = 2 ∨ palette z.t = true := by
  have he : tick z = z := by
    simp only [tick,hx]
    rfl
  unfold checked at hc
  obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
  have hp : walk (walk w 38) 14 = walk w 38 := of_decide_eq_true hh
  have loop (j : Nat) : walk w (38+14*j) = walk w 38 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 38+14*(j+1)=38+14*j+14 by omega,walk_add,ih,hp]
  have hz := loop n
  rw [show 38+14*n = n+(38+13*n) by omega,walk_add,hw,walk_fixed he] at hz
  rw [← hz,ite_eq_left ⟨hx,hy⟩,Bool.or_eq_true,beq_iff_eq] at ht
  exact ht

private theorem forced {t z : Tile} {a b : List Bool} {v : Bool}
    (h : Trace 1 v t z a b) (hc : checked ⟨t,v,0⟩ = true)
    (hx : z.x = 1) (hy : z.y = 0) (hb : b ≠ [true,true]) :
    palette z = true := by
  obtain ⟨n,u,hn⟩ := h.reaches 0
  exact (finish hc hn hx hy).resolve_left (fun hp => hb (mark_two hp))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem certified1 : ∀ m : Fin 64,
    checked ⟨⟨0,-1,.east,m.val⟩,true,0⟩ = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem certified2 : ∀ m : Fin 64,
    checked ⟨⟨0,1,.east,m.val⟩,true,0⟩ = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem certified3 : ∀ m : Fin 64,
    checked ⟨⟨-1,-1,.north,m.val⟩,true,0⟩ = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem certified4 : ∀ m : Fin 64,
    checked ⟨⟨-1,1,.south,m.val⟩,false,0⟩ = true := by
  decide +kernel

private theorem entry {m : Fin 64} {y : Int} {z : Tile} {a b : List Bool}
    (h : Trace 1 (decide (y ≤ 1)) ⟨0,y,.east,m.val⟩ z a b)
    (h0 : y ≠ 0) (hx : z.x = 1) (hy : z.y = 0) (hb : b ≠ [true,true]) :
    palette z = true := by
  by_cases hlo : y < -1
  · cases h with
    | done => contradiction
    | active _ hh _ => dsimp at hh; omega
    | under _ _ ht =>
      rw [decide_eq_true (show y ≤ 1 by omega)] at ht
      exact forced ht (certified3 m) hx hy hb
    | above _ hh _ _ _ => dsimp at hh; omega
  by_cases hhi : 1 < y
  · cases h with
    | done => contradiction
    | active _ hh _ => dsimp at hh; omega
    | under _ hh _ => dsimp at hh; omega
    | above _ _ _ hc ht =>
      rw [hc rfl] at ht
      exact forced ht (certified4 m) hx hy hb
  have he : y = -1 ∨ y = 1 := by omega
  rcases he with he|he <;> subst y
  · exact forced h (certified1 m) hx hy hb
  · exact forced h (certified2 m) hx hy hb

private theorem bottom {s : State} {n : Nat} {X Y : Int} (h : Route 1 X Y s n) :
    drops X (Y-2) s n ≠ [true,true] := by
  have hr : Route 0 X (Y-2) s n := by
    refine ⟨Or.inl rfl,?_,h.band,?_,by intro e; contradiction⟩
    · rw [h.aligned]; omega
    · rw [h.exit rfl]; omega
  by_cases he : Y-2 < s.pos.2
  · exact no_right_pair hr he
  have hend : Y-1 ≤ (run s n).pos.2 := by rw [h.exit rfl]; omega
  obtain ⟨k,_,hkn,hpos,_,hpre⟩ := first_up (by omega) hend
  have hz : drops X (Y-2) s k = [] :=
    drops_empty (fun i hi => Or.inl (by have := hpre i hi; omega))
  rw [drops_split X (Y-2) s hkn,hz,List.nil_append]
  exact no_right_pair (hr.skip hkn) (by omega)

theorem exit_palette {s : State} {n : Nat} {X Y : Int}
    (h : Route 1 X Y s n) (hx : s.pos.1 = X) (hd : s.dir = .east)
    (hw : ∀ j, s.board (X,j) = false) :
    (run s n).board (X,Y-1) = false ∧
    (run s n).board (X,Y+1) = !(run s n).board (X,Y) := by
  let y := s.pos.2-Y
  have h0 : y ≠ 0 := by
    have ha := h.aligned
    simp only [axisParity,weight,hx,hd,Direction.horizontal,↓reduceIte] at ha
    unfold y
    omega
  obtain ⟨m,hm⟩ := encode (s := s) (hi := 1) (X := X) (Y := Y) (x := 0) (y := y)
    (Or.inr rfl) (by omega) (by unfold y; omega) hd (fun _ => hw)
  have hv : Virgin 1 X Y s (decide (y ≤ 1)) := by
    intro he
    have := of_decide_eq_true he
    unfold y at this
    exact ⟨rfl,hw _,Or.inl (by omega)⟩
  obtain ⟨z,ht,hz⟩ := h.project hm hv
  have hm' := (hz.resolve_left (by intro h; have := h.1; contradiction)).2
  have hx' := hm'.x
  have hy' := hm'.y
  rw [h.exit rfl] at hx' hy'
  have hp := entry (m := m) ht h0 (by omega) (by omega) (bottom h)
  have cell (j : Int) (hj : -1 ≤ j) (hj' : j ≤ 1) :
      (run s n).board (X,Y+j) = color 1 z 0 j := by
    simpa only [Int.add_zero] using hm'.board 0 j (by omega) (by omega) hj hj'
  rw [show Y-1=Y+(-1) by omega,cell (-1) (by omega) (by omega),
    cell 1 (by omega) (by omega)]
  have e := cell 0 (by omega) (by omega)
  rw [Int.add_zero] at e
  rw [e]
  unfold palette at hp
  cases h₁ : color 1 z 0 (-1) <;> cases h₂ : color 1 z 0 0 <;> cases h₃ : color 1 z 0 1 <;>
    rw [h₁,h₂,h₃] at hp <;> first | contradiction | decide

end LangtonsAnt.StripTile

namespace LangtonsAnt.FrontFlux.Crossing

/-- Every fresh crossing staying within three columns leaves a white
south neighbor and two complementary colors at and above the exit. -/
theorem narrow_palette {s : State} {n : Nat} {X Y : Int}
    (h : Crossing s n X Y) (hb : ∀ k, k < n → X-2 ≤ (run s k).pos.1) :
    (run s n).board (X,Y-1) = false ∧
    (run s n).board (X,Y+1) = !(run s n).board (X,Y) := by
  have hr : StripTile.Route 1 X Y s n := by
    refine ⟨Or.inr rfl,?_,fun k hk => ⟨hb k hk,h.first k hk⟩,
      by intro e; contradiction,fun _ => h.arrive⟩
    rw [← axisParity_run s n]
    simp only [axisParity,weight,h.arrive,h.arrival,Direction.horizontal,↓reduceIte]
    omega
  exact StripTile.exit_palette hr h.start h.facing h.white

end LangtonsAnt.FrontFlux.Crossing
