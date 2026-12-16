import RidgeEdge

namespace LangtonsAnt.Oblique.Ridge

variable {A Y : Int} {s : State} {r : Row} {N q z w : Nat}
    {dest : Nat → Row} {D : Row → Prop}

theorem hold_inner (ho : s.pos.1 < A ∨ Outside s A Y r.depth)
    (hi : Inner A Y s.board (base r) z) : Inner A Y (step s).board (base r) z := by
  rcases ho with ho|ho
  · intro k h hk hl p hp hw
    change flip s.board s.pos p = _
    rw [flip_other _ (by intro he;subst p;omega : p ≠ s.pos),hi k h hk hl p hp hw]
  · unfold Outside at ho
    apply hi.keep
    unfold base
    split <;> rename_i he <;> simp at he <;> omega

theorem hold_extra (ho : s.pos.1 < A ∨ Outside s A Y r.depth)
    (he : Extra A Y r w s.board) : Extra A Y r w (step s).board := by
  intro h0
  rcases ho with ho|ho
  · intro h hh hl p hp hw
    change flip s.board s.pos p = _
    rw [flip_other _ (by intro hx;subst p;omega : p ≠ s.pos),he h0 h hh hl p hp hw]
  · unfold Outside at ho
    apply (he h0).keep
    omega

theorem entering (hs : Stop s A Y N)
    (ho : s.pos.1 < A ∨ Outside s A Y q)
    (hn : ¬ ((step s).pos.1 < A ∨ Outside (step s) A Y q)) (ht : 0 < N) :
    ∃ p, At (step s) A Y q p (V false) := by
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  have hx : A ≤ (step s).pos.1 := by omega
  have hprev : A-1 ≤ s.pos.1 := by
    rw [hm] at hx
    cases hd : (step s).dir <;> rw [hd] at hx <;> simp [move] at hx <;> omega
  have hh : Y < weight s.pos := hs.past 0 ht hprev
  unfold Outside at ho hn
  have hp : s.pos.1-A-(weight s.pos-Y)<q := by omega
  have hd : (step s).dir = .south := by
    rw [hm] at hn
    cases he : (step s).dir <;> rw [he] at hn <;>
      simp [move,weight] at hn hp <;> first | rfl | omega
  refine ⟨(weight (step s).pos-Y).toNat,?_,?_,hd⟩ <;>
    rw [hm,hd] at hn ⊢ <;> simp only [move,weight] at hn hp hh ⊢ <;> omega

theorem ready_false (htab : Closed D) (hs : Stop s A Y N) (hr : Ready D A Y s) :
    False := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    obtain ⟨r,w,hr,hw,hi,he,h⟩ := hr
    obtain ⟨dest,hd,hc⟩ := htab.step _ hr
    have hl := level hc
    rcases h with ⟨ho,hu⟩|⟨h0,p,ha,hm⟩
    · have hn : 0 < N := by
        rcases ho with hw|hx
        · cases N with
          | succ _ => omega
          | zero =>
            have := hs.endX
            rw [run_zero] at this
            omega
        · exact hs.outside hl.1 hx
      have hi' := hold_inner ho hi
      have he' := hold_extra ho he
      have hs' := hs.next hn
      by_cases hnext : (step s).pos.1 < A ∨ Outside (step s) A Y r.depth
      · exact ih _ (by omega : N-1<N) hs' ⟨r,w,hr,hw,hi',he',.inl ⟨hnext,hu⟩⟩
      obtain ⟨p,ha⟩ := entering hs ho hnext hn
      by_cases h0 : r.depth = 0
      · rw [h0] at ha
        exact top_sound hd hr h0 hs' ha hi' he' hw (hu h0) hc
          (fun _ _ h => ih _ (by omega))
      · have hp := port_mem ha hs' hl.1
        have hv := ha.space hs'
        simp only [check,beq_iff_eq,ite_eq_right h0,Bool.and_eq_true,List.all_eq_true,
          Bool.or_eq_true,decide_eq_true_eq] at hc
        have hm := (hc.2 _ hp).resolve_left (by omega)
        exact door_sound hd hl.2 hs' (by rw [show base r=r.depth by simp [base,h0]];exact ha)
          hi' (fun h => False.elim (h0 h)) (by decide) hm (fun _ _ h => ih _ (by omega))
    · exact top_sound hd hr h0 hs ha hi he hw hm hc (fun _ _ h => ih _ h)

theorem obstruct (htab : Closed D) (hw : s.pos.1 < A)
    (hf : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (ha : Y%2=axisParity s)
    (hh : ∀ i, i ≤ N → (run s i).pos.1 < A+13)
    (hl : ∀ i, i < N → A-1 ≤ (run s i).pos.1 → Y < weight (run s i).pos)
    (hx : A+7 ≤ (run s N).pos.1) (hy : weight (run s N).pos=Y) : False := by
  obtain ⟨r,hr,h0,hz,ht⟩ := htab.initial
  refine ready_false htab ⟨ha,hx,hy,hh,hl⟩
    ⟨r,0,hr,by decide,?_,?_,.inl ⟨.inl hw,fun _ => ht⟩⟩
  · intro k h _ _ p hp _
    simp [hf p (by omega),hz]
  · intro _ h _ _ p hp _
    simp [hf p (by omega)]

end LangtonsAnt.Oblique.Ridge
