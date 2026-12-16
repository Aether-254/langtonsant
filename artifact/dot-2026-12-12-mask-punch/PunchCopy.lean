import PunchInsert

/-!
# Compressed transcript copies and a smaller initial ink bound
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

open Corner.Tip Span

theorem tape_panel (n : Nat) (s : State) : tape n s=panel s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tape,ih,panel,panel,List.range_succ_eq_map,List.map_cons,List.map_map]
    refine congrArg (List.cons (s.board s.pos)) (List.map_congr_left ?_)
    intro i _
    change readColor (run s 1) i=readColor s (i+1)
    rw [read_at,Nat.add_comm]

theorem write_tick (z : Point) (d : Direction) (b : Bool) (bs : List Bool) :
    (write z d (b::bs)).length≤
      (write (move z (turn b d)) (turn b d) bs).length+(if b then 1 else 0) := by
  rw [write]
  have hu := List.length_filter_le (fun p => p != z) (write (move z (turn b d)) (turn b d) bs)
  split
  · rw [List.length_cons];omega
  omega

theorem fill_ink (z : Point) (d : Direction) (hs xs : List Nat) (r : Nat) :
    (write z d (fill hs xs r)).length≤(free hs xs).length := by
  induction xs generalizing z d r with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [fill]
    by_cases hi : i∈hs
    · have he : free hs (i::xs)=free hs xs := by
        rw [free,List.filter_cons_of_neg (by simp [hi])];rfl
      rw [ite_eq_left hi,he]
      exact Nat.le_trans (write_tick _ _ _ _) (ih _ _ _)
    have he : free hs (i::xs)=i::free hs xs := by
      rw [free,List.filter_cons_of_pos (by simp [hi])];rfl
    rw [ite_eq_right hi,he,List.length_cons]
    exact Nat.le_trans (write_tick _ _ _ _) (Nat.add_le_add (ih _ _ _) (by split <;> omega))

theorem ink_bound (p a r : Nat) :
    (seed p a (inflate p a r)).black.length≤width p a := by
  unfold seed
  rw [decode,←positions_size]
  exact fill_ink _ _ _ _ _

variable {p a : Nat} {s : State}

theorem recovers (h : Rail s p a) :
    Code.bits (window p a) (inflate p a (tag p a s))=tape (window p a) s := by
  rw [decode,tag,positions,fill_pack (fun _ hi => omitted h hi),tape_panel]
  rfl

theorem copy (h : Rail s p a) :
    Copy s (seed p a (inflate p a (tag p a s))).toState := by
  have hc (n : Nat) (hn : window p a≤n) : s.board (run s n).pos=false :=
    (h.posts 0).fresh 0 (Nat.le_refl _) _ (h.guard hn)
  have hd : (translate (origin s) s).dir=.east := (h.posts 0).face 0 (Nat.le_refl _)
  have he : tape (window p a) (translate (origin s) s)=tape (window p a) s := by
    rw [tape_panel,tape_panel,panel,panel]
    exact List.map_congr_left (fun _ _ => translate_readColor _ _ _)
  have hf : seed p a (inflate p a (tag p a s))=trim (translate (origin s) s) (window p a) := by
    unfold seed trim
    rw [recovers h,he,hd,centered]
  rw [hf]
  exact trim_copy hc

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.tape_panel
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.write_tick
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fill_ink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.ink_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.recovers
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.copy
