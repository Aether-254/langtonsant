import EdgeSound
import SextantSound

/-! The west-edge bound at depth six. Between visits to this triangle
the trajectory need not obey a global strip condition. -/
namespace LangtonsAnt.Oblique.Flow.Sextant
open Roof

variable {C : Credit} {o : Point} {s : State} {f i b x : Nat}

theorem Transit.out (h : Transit C f b (rel o s.pos) s.dir x)
    (hu : ¬ above 6 (rel o s.pos)) (hp : ¬ inside 6 (rel o s.pos)) : x ≤ C b := by
  cases f with
  | zero => contradiction
  | succ k =>
    rw [Transit,ite_eq_right hp] at h
    exact h.resolve_left hu

theorem Transit.step_in (h : Transit C (f+1) b (rel o s.pos) s.dir x)
    (ha : Agree 6 o s.board b) (hp : inside 6 (rel o s.pos)) :
    Transit C f (b ^^^ 2^idx (rel o s.pos)) (rel o (step s).pos) (step s).dir
      (x+fee true o s) := by
  have hu : ¬above 6 (rel o s.pos) := by unfold inside at hp;unfold above;omega
  rw [Transit,ite_eq_left hp] at h
  simp only [fee,step,rel_move,ha s.pos hp]
  exact h.resolve_left hu

private theorem idle (h : x ≤ C b) (hp : ¬ inside 6 (rel o s.pos)) :
    Transit C 1 b (rel o s.pos) s.dir x := by
  rw [Transit,ite_eq_right hp]
  exact .inr h

theorem Book.enter (book : Book C) (hx : 0 < x) (hle : x ≤ C b)
    (ho : ¬inside 6 (rel o s.pos)) (hu : ¬above 6 (rel o s.pos))
    (hi : inside 6 (rel o (step s).pos)) (ha : (weight o+7)%2 = axisParity s) :
    Transit C 64 b (rel o (step s).pos) (step s).dir x := by
  obtain ⟨j,hj,hp⟩ := entry_port ho hu hi (by omega)
  have hh := book.ports b j x hj hx hle
  rcases hp with ⟨h,pos,dir⟩|⟨h,pos,dir⟩
  · rw [pos,dir]
    rw [ite_eq_left (show j%2=0 by omega)] at hh
    exact hh
  · rw [pos,dir]
    rw [ite_eq_right (show j%2≠0 by omega)] at hh
    exact hh

theorem Book.trace (book : Book C) (hf : Fresh s o 6)
    (ha : (weight o+7)%2=axisParity s) (i : Nat) :
    ∃ b k, Agree 6 o (run s i).board b ∧
      Transit C k b (rel o (run s i).pos) (run s i).dir (paid true s o i+1) := by
  induction i with
  | zero =>
    refine ⟨0,1,?_,idle book.initial hf.start⟩
    intro p hp
    simp [hf.blank p hp]
  | succ i ih =>
    obtain ⟨b,k,hb,hk⟩ := ih
    rw [paid,Nat.add_right_comm _ _ 1]
    by_cases hi : inside 6 (rel o (run s i).pos)
    · cases k with
      | zero => contradiction
      | succ k => exact ⟨_,k,hb.flip_in hi,hk.step_in hb hi⟩
    rw [no_fee true hi,Nat.add_zero]
    have hx := hk.out (hf.roof i) hi
    by_cases hp : inside 6 (rel o (run s (i+1)).pos)
    · exact ⟨b,64,hb.flip_out hi,book.enter (by omega) hx hi (hf.roof i) hp
        (ha.trans (axisParity_run s i).symm)⟩
    exact ⟨b,1,hb.flip_out hi,idle hx hp⟩

theorem Book.cap_inside (book : Book C) (hf : Fresh s o 6)
    (ha : Agree 6 o (run s i).board b)
    (h : Transit C f b (rel o (run s i).pos) (run s i).dir x) : x ≤ 53 := by
  induction f generalizing i b x with
  | zero => contradiction
  | succ f ih =>
    by_cases hp : inside 6 (rel o (run s i).pos)
    · have := ih (i:=i+1) (ha.flip_in hp) (h.step_in ha hp)
      omega
    exact Nat.le_trans (h.out (hf.roof i) hp) (book.cap b)

theorem Book.edge (book : Book C) (hf : Fresh s o 6)
    (ha : (weight o+7)%2=axisParity s) (i : Nat) :
    count s o (move o .west) i ≤ 52 := by
  have hne : s.pos ≠ o := by
    intro he
    apply hf.start
    rw [(zero_iff _ _).mpr he]
    simp [inside,weight]
  obtain ⟨b,k,hb,hk⟩ := book.trace hf ha (i+1)
  have := book.cap_inside hf hb hk
  exact Nat.le_trans (count_bound true hne i) (by omega)

#print axioms Book.trace
#print axioms Book.cap_inside
#print axioms Book.edge
end LangtonsAnt.Oblique.Flow.Sextant
