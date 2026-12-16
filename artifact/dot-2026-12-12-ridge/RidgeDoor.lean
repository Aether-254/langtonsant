import RidgeWalk

namespace LangtonsAnt.Oblique.Ridge

def Extra (A Y : Int) (r : Row) (w : Nat) (a : Board) :=
  r.depth = 0 → Top A Y a w

def Ready (D : Row → Prop) (A Y : Int) (s : State) : Prop :=
  ∃ r w, D r ∧ w < 4096 ∧ Inner A Y s.board (base r) r.mask ∧
    Extra A Y r w s.board ∧
    (((s.pos.1 < A ∨ Outside s A Y r.depth) ∧ (r.depth = 0 → (r.lane 0).testBit w = true)) ∨
      (r.depth = 0 ∧ ∃ p, At s A Y 0 p (V true) ∧ (r.lane p).testBit w = true))

variable {A Y : Int} {s : State} {r t : Row} {N z h w p : Nat}
    {dest : Nat → Row} {D : Row → Prop}

theorem base_pos (r : Row) : 0 < base r := by
  unfold base
  split <;> first | decide | rename_i h; simp at h;omega

theorem level {r : Row} (hc : check r dest = true) :
    r.depth ≤ 3 ∧ base r ≤ 3 := by
  by_cases he : r.depth = 0
  · simp [base,he]
  · simp only [check,beq_iff_eq,ite_eq_right he,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact ⟨hc.1,by simp [base,he,hc.1]⟩

theorem link_sound
    (ht : D t) (hw : w < 4096)
    (hh : (link r t z h).testBit w = true)
    (ha : At s A Y (base r-1) h (V true))
    (hi : Inner A Y s.board (base r) z) (he : Extra A Y r w s.board) :
    Ready D A Y s := by
  unfold link at hh
  split at hh
  next hd =>
    simp only [beq_iff_eq] at hd
    split at hh
    next h0 =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h0
      have hq : base r = 1 := by simp [base,h0.1]
      have hq' : base t = 1 := by simp [base,hd]
      refine ⟨t,w,ht,hw,?_,(fun _ => he h0.1),.inr ⟨hd,h,?_,hh⟩⟩
      · rw [←h0.2,hq',←hq]; exact hi
      · simpa [hq] using ha
    · simp at hh
  next hd =>
    simp only [beq_iff_eq] at hd
    split at hh
    next hq =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hq
      have hp := base_pos r
      refine ⟨t,0,ht,by decide,?_,(fun h0 => False.elim (hd h0)),.inl ⟨?_,fun h0 => False.elim (hd h0)⟩⟩
      · rw [←hq.2,show base t = t.depth by simp [base,hd]]
        exact hi.forget hq.1.1
      · unfold Outside
        have := ha.col
        have := ha.height
        omega
    · simp at hh

theorem door_sound (hd : ∀ j, D (dest j)) (hl : base r ≤ 3)
    (hs : Stop s A Y N) (ht : At s A Y (base r) p (V false))
    (hi : Inner A Y s.board (base r) r.mask)
    (he : Extra A Y r w s.board) (hw : w < 4096)
    (hm : (door r dest p).testBit w = true)
    (ih : ∀ (a : State) (m : Nat), m ≤ N → Stop a A Y m → Ready D A Y a → False) :
    False := by
  by_cases hp : p = 0
  · have := ht.floor hs hp
    omega
  rw [door,ite_eq_right (by simp [hp] : ¬ (p == 0) = true)] at hm
  apply walk_sound (n:=80) (base_pos r) _ hs ht hi he
  · cases hx : walk (base r) 80 r.mask (base r) p false with
    | bad => rw [hx] at hm; simp at hm
    | clear => trivial
    | back z h =>
      rw [hx] at hm
      intro a m hx hs' ht' hi' he'
      exact ih a m hx hs' (link_sound (hd p) hw hm ht' hi' he')
  · intro a u hh hr h0
    exact (hr h0).keep hh

end LangtonsAnt.Oblique.Ridge
