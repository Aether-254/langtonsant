import FoldMachine

/-!
# Executable replay of the physical projection

The input list is not guessed in this lemma: it is the precise suffix
of the remaining left-cut launches, in their original order. The fuel
is the number of complete pairs remaining on the folded tape.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {T P t a e n : Nat} {v : Point} {q : List Ticket} {b : Board}

theorem Panel.walk (h : Panel s T P v 0) (hl : LastEastCrossing s 0 e)
    (c : Cursor s v t a q) (ht : t<e+1+P)
    (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<v.1)
    (hd : (run s t).dir.horizontal=true)
    (hb : agrees v.1 b (run s t)) (hn : (tape s 0 v.1 t).length+2*n=P) :
    ∃ l, eastEntries 0 s (e+1+P)=eastEntries 0 s t ++ l ∧
      walker v n (frame (run s t) b) (row s a) q (l.map (row s))=true := by
  have hp := h.period
  have hm := h.advance
  have hlen : (tape s 0 v.1 (e+1+P)).length=P := by
    simpa only [Int.zero_add] using h.tape_length hl
  have hz : (run s (e+1+P)).pos.1=v.1 := by
    simpa only [Int.zero_add] using (h.terminal_pose hl).1
  induction n generalizing t a b q with
  | zero =>
    have hstep := inside_tick hx
    have hle := tape_monotone s v.1 (show t+1≤e+1+P by omega)
    omega
  | succ n ih =>
    have hx' : 0≤(run s (t+1)).pos.1 ∧ (run s (t+1)).pos.1<v.1 := by
      rw [same_column hd];exact hx
    have hlt : t+2≤e+1+P := by
      by_cases he : t+1=e+1+P
      · rw [he] at hx';omega
      omega
    have hn' : (tape s 0 v.1 (t+2)).length+2*n=P := by rw [tick_both hx hd];omega
    obtain ⟨c',hc'⟩ := c.next hx'.1 hx'.2
    obtain ⟨b',he,hb'⟩ := hb.pair hx hd
    by_cases hw : (run s (t+2)).pos.1<0
    · obtain ⟨i,_,hi,hg,cn,hnew⟩ := h.load hl c' hw
      obtain ⟨hpos,hdir⟩ := crossing_pose cn.start
      have hX : (run s (i+1)).pos=(0,row s i) := by
        have h₀ := congrArg Prod.fst hpos
        exact Prod.ext h₀ rfl
      obtain ⟨l,hl',hgo⟩ := ih cn (by omega) (by rw [hX];exact ⟨Int.le_refl _,hm⟩)
        (by rw [hdir];rfl) (hb'.gap hg) (by rw [hg.tape_fixed]; exact hn')
      refine ⟨i::l,by rw [hl',hnew,hc',List.append_assoc,List.singleton_append],?_⟩
      rw [walker.eq_def]
      dsimp only
      rw [he]
      simp only [frame,hw,ite_true,List.map_cons]
      simpa only [frame,hX,hdir] using hgo
    by_cases hs : (run s (t+2)).pos.1<v.1
    · have hi : t+2<e+1+P := by
        by_cases he' : t+2=e+1+P
        · rw [he'] at hs;omega
        omega
      have hnn := Int.le_of_not_gt hw
      obtain ⟨cn,hnew⟩ := c'.next hnn hs
      have hd' : (run s (t+2)).dir.horizontal=true := by
        rw [change_axis,change_axis,hd];rfl
      obtain ⟨l,hl',hgo⟩ := ih cn hi ⟨hnn,hs⟩ hd' hb' hn'
      refine ⟨l,by rw [hl',hnew,hc'],?_⟩
      rw [walker.eq_def]
      dsimp only
      rw [he]
      simp only [frame,hw,ite_false,hs,ite_true]
      exact hgo
    rcases h.call hl c' hx'.2 (Int.le_of_not_gt hs) with
      ⟨hq,hend,hy,hnew⟩|⟨y,z,qs,j,hq,hy,hj,hg,cn,hnew,hpos,hdir⟩
    · have heq : t+2=e+1+P := by omega
      have hn0 : n=0 := by rw [heq,hlen] at hn';omega
      refine ⟨[],by rw [←heq,hnew,hc',List.append_nil],?_⟩
      rw [walker.eq_def]
      dsimp only
      rw [he]
      simp only [frame,hw,ite_false,hs,hq,List.map_nil,decide_eq_true_eq]
      exact ⟨hy,hn0,True.intro⟩
    · have hxj : 0≤(run s j).pos.1 ∧ (run s j).pos.1<v.1 := by rw [hpos];simp only;omega
      obtain ⟨l,hl',hgo⟩ := ih cn hj hxj (by rw [hdir];rfl) (hb'.gap hg)
        (by rw [hg.tape_fixed];exact hn')
      refine ⟨l,by rw [hl',hnew,hc'],?_⟩
      rw [walker.eq_def]
      dsimp only
      rw [he]
      simp only [frame,hw,ite_false,hs,hq,Bool.and_eq_true]
      exact ⟨decide_eq_true hy,by simpa only [frame,hpos,hdir] using hgo⟩

#print axioms Panel.walk

end LangtonsAnt.FreshPieces.Fold
