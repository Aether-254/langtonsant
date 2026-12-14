import FoldTape

/-!
# The tape consists of complete pairs

The first observation of a pair has a horizontal heading; the next
step is vertical and stays in the same column. The terminal state is
outside the panel. Thus the chronological tape is exactly the
concatenation of pairs, not merely an equal-count multiset.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {T P n i e : Nat} {v : Point} {X R : Int}

def arrival (s : State) (X R : Int) (t : Nat) : Bool :=
  inBlock s X R t && (run s t).dir.horizontal

def second (s : State) (X R : Int) (t : Nat) : Bool :=
  inBlock s X R t && !(run s t).dir.horizontal

def pairs (s : State) (X R : Int) (n : Nat) : List Nat :=
  (List.range n).filter (arrival s X R)

theorem mem_pairs : i∈pairs s X R n ↔
    i<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<R ∧ (run s i).dir.horizontal=true := by
  simp only [pairs,arrival,inBlock,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem change_axis (s : State) (t : Nat) :
    (run s (t+1)).dir.horizontal= !(run s t).dir.horizontal := by
  change (turn _ (run s t).dir).horizontal=_
  cases (run s t).board (run s t).pos <;> cases (run s t).dir <;> rfl

theorem same_column (h : (run s i).dir.horizontal=true) :
    (run s (i+1)).pos.1=(run s i).pos.1 := by
  have hc := change_axis s i
  have hm : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
  rw [hm]
  rw [h] at hc
  cases hd : (run s (i+1)).dir <;> rw [hd] at hc <;> first | rfl | contradiction

theorem second_next (s : State) (X R : Int) (t : Nat) :
    second s X R (t+1)=arrival s X R t := by
  rw [second,change_axis,arrival,Bool.not_not]
  cases hd : (run s t).dir.horizontal
  · rw [Bool.and_false,Bool.and_false]
  · simp only [inBlock,same_column hd]

theorem pair_prefix (hw : s.pos.1<X) (R : Int) (n : Nat) :
    tape s X R n ++ (if second s X R n then [n] else []) =
      (pairs s X R n).flatMap fun j => [j,j+1] := by
  induction n with
  | zero =>
    simp [tape,pairs,second,inBlock,Int.not_le_of_gt hw]
  | succ n ih =>
    have hu : tape s X R (n+1)=tape s X R n ++ (if inBlock s X R n then [n] else []) := by
      simp only [tape,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
    have hv : pairs s X R (n+1)=pairs s X R n ++ (if arrival s X R n then [n] else []) := by
      simp only [pairs,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
    rw [hu,hv,List.flatMap_append,←ih,second_next]
    cases h : inBlock s X R n <;> cases d : (run s n).dir.horizontal <;>
      simp [second,arrival,h,d]

private theorem twice (l : List Nat) : (l.flatMap fun i => [i,i+1]).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp only [List.length_cons,List.length_nil]
    omega

theorem Panel.terminal_pose (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    (run s (e+1+P)).pos.1=X+v.1 ∧ (run s (e+1+P)).dir=.east := by
  rw [show e+1+P=e+P+1 by omega]
  have ho := crossing_pose (h.lift_launch hl.1)
  exact ⟨congrArg Prod.fst ho.1,ho.2⟩

theorem Panel.paired (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    tape s X (X+v.1) (e+1+P)=
      (pairs s X (X+v.1) (e+1+P)).flatMap fun j => [j,j+1] := by
  have hw : s.pos.1<X := h.far 0 (Nat.zero_le _)
  have ht := pair_prefix hw (X+v.1) (e+1+P)
  have hz : second s X (X+v.1) (e+1+P)=false := by
    simp only [second,inBlock,(h.terminal_pose hl).1,Int.lt_irrefl,and_false,
      decide_false,Bool.false_and]
  simpa only [hz,Bool.false_eq_true,ite_false,List.append_nil] using ht

theorem Panel.pair_count (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    2*(pairs s X (X+v.1) (e+1+P)).length=P := by
  rw [←twice,←h.paired hl,h.tape_length hl]

#print axioms Panel.terminal_pose
#print axioms Panel.paired
#print axioms Panel.pair_count

end LangtonsAnt.FreshPieces.Fold
