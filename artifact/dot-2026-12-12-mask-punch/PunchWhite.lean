import PunchLength

/-!
# Every post in a certified eastern rail forces two white reads
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

open Corner.Tip

variable {p a j i : Nat} {s t : State}

theorem white_pair (hf : Fresh s) (hd : s.dir=.east) :
    readColor s 0=false ∧ readColor s 1=false := by
  have he := hf s.pos (Int.le_refl _)
  refine ⟨he,?_⟩
  change flip s.board s.pos (move s.pos (turn (s.board s.pos) s.dir))=false
  rw [he,hd]
  change flip s.board s.pos (s.pos.1,s.pos.2-1)=false
  rw [flip_other _ (by intro h;have := congrArg Prod.snd h;dsimp only at this;omega)]
  exact hf _ (Int.le_refl _)

theorem post_pair (h : Rail s p a) (j : Nat) :
    readColor s (tick p j)=false ∧ readColor s (tick p j+1)=false := by
  have hp := h.posts j
  have hh := white_pair (hp.fresh j (Nat.le_refl _)) (hp.face j (Nat.le_refl _))
  rw [read_at,read_at,Nat.add_zero] at hh
  exact hh

theorem omitted (h : Rail s p a) (hi : i∈holes p a) : readColor s i=false := by
  obtain ⟨j,_,he⟩ := in_pairs.mp hi
  rcases he with rfl|rfl
  · exact (post_pair h j).1
  exact (post_pair h j).2

theorem every_launch (h : Rail s p a) (j : Nat) (hi : i∈holes p a) :
    readColor s (tick p j+i)=false := by
  rw [←read_at]
  exact omitted (h.after j) hi

def tag (p a : Nat) (s : State) := pack (readColor s) (positions p a)

theorem tag_lt (p a : Nat) (s : State) : tag p a s<cap p a := by
  have hh := pack_lt (readColor s) (positions p a)
  rw [positions_size] at hh
  exact hh

theorem tag_eq (hs : Rail s p a) (ht : Rail t p a)
    (he : tag p a s=tag p a t) (i : Nat) (hi : i<window p a) :
    readColor s i=readColor t i := by
  by_cases hh : i∈holes p a
  · rw [omitted hs hh,omitted ht hh]
  apply pack_unique he
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [hh]⟩

theorem pump (h : Rail s p a) :
    ∃ i k : Nat, ∃ w : Point, 0<k ∧ i+k≤cap p a ∧ w.1=↑(k*a) ∧
      HighwayFrom (run s (tick p i)) 0 (tick p k) w ∧
      ∀ n, readColor (run s (tick p i)) n=readColor (run s (tick p i)) (n+tick p k) := by
  obtain ⟨i,j,hij,hj,he⟩ := repeat_index (fun i _ => tag_lt p a (run s (tick p i)))
  have hh : Matches (run s (tick p i)) p a (j-i) := by
    intro n hn
    rw [Nat.add_comm n (tick p (j-i)),←read_at,←run_add,pair_tick p (Nat.le_of_lt hij)]
    exact tag_eq (h.after i) (h.after j) he n hn
  obtain ⟨w,hw,hg,hr⟩ := (h.after i).lock (k:=j-i) (by omega) hh
  exact ⟨i,j-i,w,by omega,by omega,hw,hg,hr⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.white_pair
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.post_pair
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.omitted
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.every_launch
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.tag_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.tag_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.pump
