import FoldCycle

/-!
# Chronological arrival lists

The list visits s X n counts east-facing states at X during [0,n),
including an initial pose when appropriate. In particular it counts
the start of an artificial launch at x=0. Away from the initial
position it agrees exactly with the ordered crossing heights.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay DiagonalStrip

def stamp (s : State) (X : Int) : List Int :=
  if s.dir=.east ∧ s.pos.1=X then [s.pos.2] else []

def visits (s : State) (X : Int) : Nat → List Int
  | 0 => []
  | n+1 => visits s X n ++ stamp (run s n) X

variable {s u : State} {X : Int} {v : Point} {i n : Nat}

theorem visits_add (s : State) (X : Int) (i n : Nat) :
    visits s X (i+n) = visits s X i ++ visits (run s i) X n := by
  induction n with
  | zero => rw [Nat.add_zero,visits,List.append_nil]
  | succ n ih =>
    rw [←Nat.add_assoc,visits,ih,visits.eq_2 (run s i),run_add s,List.append_assoc]

theorem stamp_off (hx : s.pos.1<X) : stamp s X=[] :=
  ite_eq_right (fun h => Int.ne_of_lt hx h.2)

theorem visits_off (hx : s.pos.1+(n:Int)≤X) : visits s X n=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := x_le_xstart_add_time s n
    rw [visits,stamp_off (by omega),List.append_nil]
    exact ih (by omega)

theorem pose_crossing (hd : (run s (i+1)).dir=.east) (hx : (run s (i+1)).pos.1=X) :
    Crossing X s i := by
  have he : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
  have hp := congrArg Prod.fst he
  simp only [hd,move] at hp
  unfold Crossing East
  omega

theorem visits_entries (s : State) (X : Int) (n : Nat) :
    visits s X (n+1)=stamp s X ++ (eastEntries X s n).map (row s) := by
  induction n with
  | zero => simp [visits,eastEntries]
  | succ n ih =>
    rw [visits,ih]
    by_cases hc : Crossing X s n
    · have hx : (run s (n+1)).pos.1=X := congrArg Prod.fst (crossing_pose hc).1
      rw [entries_enter hc,List.map_append,List.map_singleton,List.append_assoc,
        stamp.eq_def (run s (n+1)),ite_eq_left ⟨(crossing_pose hc).2,hx⟩]
      rfl
    · rw [entries_skip hc,stamp.eq_def (run s (n+1)),
        ite_eq_right (fun h => hc (pose_crossing h.1 h.2)),List.append_nil]

theorem visits_zero (hd : s.dir=.east) (hp : s.pos.1=0) (hn : 0<n)
    (hx : ∀ j, j<n → 0≤(run s j).pos.1) : visits s 0 n=[s.pos.2] := by
  obtain ⟨n,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have he : eastEntries 0 s n=[] := entries_flat (Nat.zero_le _)
    (fun j _ hj hc => hc.1 (hx j (by omega)))
  rw [visits_entries,he,stamp,ite_eq_left ⟨hd,hp⟩]
  rfl

theorem stamp_shift (hp : u.pos=addPoint s.pos v) (hd : u.dir=s.dir) (X : Int) :
    stamp u (X+v.1)=(stamp s X).map (·+v.2) := by
  simp only [stamp,hd,hp,addPoint,Int.add_left_inj]
  split <;> rfl

theorem visits_shift (s u : State) (v : Point) (X : Int)
    (h : ∀ j, j<n → (run u j).pos=addPoint (run s j).pos v ∧ (run u j).dir=(run s j).dir) :
    visits u (X+v.1) n=(visits s X n).map (·+v.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hp,hd⟩ := h n (by omega)
    rw [visits,visits.eq_2 s X,List.map_append,stamp_shift hp hd,ih (fun j hj => h j (by omega))]

#print axioms visits_entries
#print axioms visits_zero
#print axioms visits_shift

end LangtonsAnt.FreshPieces.Fold
