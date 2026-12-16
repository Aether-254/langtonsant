import TurnDecoder

/-!
# Physical seed reconstruction after heading-aware decoding
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

open Corner.Tip Span

def code (p a : Nat) (s : State) := encoded p a s (List.range (window p a))

def expand (p a r : Nat) := pack id (restore p a .east (List.range (window p a)) r)

theorem code_lt (p a : Nat) (s : State) : code p a s<size p a := by
  have hh := pack_lt (readColor s) (visible p a)
  rw [visible_size] at hh
  exact hh

theorem expand_lt (p a r : Nat) : expand p a r<limit p a := by
  have hh := pack_lt id (restore p a .east (List.range (window p a)) r)
  rw [restore_size,List.length_range] at hh
  exact hh

theorem expand_bits (p a r : Nat) :
    Code.bits (window p a) (expand p a r)=restore p a .east (List.range (window p a)) r := by
  have hh := bits_pack (restore p a .east (List.range (window p a)) r)
  rw [restore_size,List.length_range] at hh
  exact hh

theorem restore_ink (z : Point) (d : Direction) (p a : Nat) (xs : List Nat) (r : Nat) :
    (write z d (restore p a d xs r)).length≤(free (holes p a) xs).length := by
  induction xs generalizing z d r with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [restore]
    by_cases hi : i∈holes p a
    · have he : free (holes p a) (i::xs)=free (holes p a) xs := by
        rw [free,List.filter_cons_of_neg (by simp [hi])];rfl
      rw [show choose p a d i r=false by rw [choose,ite_eq_left hi],he]
      exact Nat.le_trans (write_tick _ _ _ _) (ih _ _ _)
    have he : free (holes p a) (i::xs)=i::free (holes p a) xs := by
      rw [free,List.filter_cons_of_pos (by simp [hi])];rfl
    rw [he,List.length_cons]
    exact Nat.le_trans (write_tick _ _ _ _) (Nat.add_le_add (ih _ _ _) (by split <;> omega))

theorem ink (p a r : Nat) : (seed p a (expand p a r)).black.length≤width p a := by
  unfold seed
  rw [expand_bits,←positions_size]
  exact restore_ink _ _ _ _ _ _

variable {p a : Nat} {s : State}

theorem recovers (h : Rail s p a) :
    Code.bits (window p a) (expand p a (code p a s))=tape (window p a) s := by
  have he := restore_encoded h 0 (window p a)
  have hd : (run s 0).dir=.east := east_post h 0
  rw [hd,←List.range_eq_range'] at he
  rw [expand_bits,tape_panel]
  exact he
theorem copy (h : Rail s p a) :
    Copy s (seed p a (expand p a (code p a s))).toState := by
  have hc (n : Nat) (hn : window p a≤n) : s.board (run s n).pos=false :=
    (h.posts 0).fresh 0 (Nat.le_refl _) _ (h.guard hn)
  have hd : (translate (origin s) s).dir=.east := (h.posts 0).face 0 (Nat.le_refl _)
  have he : tape (window p a) (translate (origin s) s)=tape (window p a) s := by
    rw [tape_panel,tape_panel,panel,panel]
    exact List.map_congr_left (fun _ _ => translate_readColor _ _ _)
  have hf : seed p a (expand p a (code p a s))=trim (translate (origin s) s) (window p a) := by
    unfold seed trim
    rw [recovers h,he,hd,centered]
  rw [hf]
  exact trim_copy hc

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.code_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.expand_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.expand_bits
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.restore_ink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.ink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.recovers
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.copy
