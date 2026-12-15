import RibbonNorth

/-!
# Soundness of one bounded batched scan

The remaining fuel dominates the true flight length, independent of
how much the checker overestimated the post-jump clock.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

variable {s : State} {f : Chart} {b : Batch} {i x y m u v n j k r : Nat}
  {next : Visit} {out : Finish}

theorem Ready.step_or_jump (h : Flight s f b n) (hn : 0<n)
    (ha : Ready s f b i n (fork b next out)) :
    ∃ j k, 0<j ∧ j+k=n ∧ Progress (run s j) f b i k next out := by
  obtain ⟨r,u,v,x,y,m,hu,hv,hl,hm,hr,hit⟩ := ha
  cases he : hidden b u v
  · cases n with
    | zero => omega
    | succ n =>
      exact ⟨1,n,by omega,by omega,h.white_or_black hu hv hl hm hr he hit⟩
  have hh : inside f b s := by
    rw [hidden,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at he
    unfold inside;omega
  obtain ⟨j,k,hj,heq,hl',hh'⟩ := h.door hh hl
  refine ⟨j,k,hj,heq,?_⟩
  have hb := h.budget.1
  rw [fork,Bool.or_eq_true,Nat.ble_eq,Nat.mul_eq,he,Bool.cond_true] at hit
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp (hit.resolve_left (by omega))
  rcases hh' with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact h.xjump hu hv hr hx heq hl' hm ha hb hc
  exact h.yjump hu hv hr hy heq hl' hm ha hb hc

theorem Ready.scans (h : Flight s f b n) (hn : 0<n) (hk : n≤k)
    (ha : Ready s f b i n (scan b out k)) :
    Done (run s n) f b i out := by
  induction k generalizing n s with
  | zero => omega
  | succ k ih =>
    rw [scan] at ha
    obtain ⟨j,q,hj,hq,hp⟩ := ha.step_or_jump h hn
    rw [←hq,run_add]
    rw [Progress] at hp
    split at hp
    next he => subst q;exact hp
    next he => exact ih (h.drop hq) (by omega) (by omega) hp

theorem Ready.prefixed {l : List Bool} (h : Flight s f b n) (hn : l.length<n)
    (hw : Entry.reads s l.length=l)
    (ha : Ready s f b i n (insist b (scan b out (n-l.length)) l)) :
    Done (run s n) f b i out := by
  have hh : n-l.length+l.length=n := by omega
  have h' : Flight s f b (n-l.length+l.length) := hh.symm ▸ h
  have ha' : Ready s f b i (n-l.length+l.length) (insist b (scan b out (n-l.length)) l) :=
    by rw [hh];exact ha
  have ht := ha'.insisted (by omega) h' hw
  have hv := ht.scans (h.drop (by omega)) (by omega) (Nat.le_refl _)
  rwa [←run_add,show l.length+(n-l.length)=n by omega] at hv

theorem of_arc (h : Arc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) :
    Flight (run s j) (chart s j b.a) b (duration b.a) := by
  refine ⟨perpendicular _ _ _,hs,hw,?_,?_⟩
  · intro a ha;rw [←run_add]
    have hu := h.ceiling (Nat.le_of_lt ha)
    have hx := h.small_u (Nat.le_of_lt ha)
    have hy := h.before ha
    have hv := travel (chart s j b.a).e (run s (j+a)) (duration b.a-a)
    rw [←run_add,show j+a+(duration b.a-a)=j+duration b.a by omega] at hv
    have ht := end_v s j b.a
    have hb : duration b.a≤57 := by cases b.a <;> decide
    have hc : stride (chart s j b.a).e (run s (j+a)).dir (duration b.a-a) ≤ 29 := by
      unfold stride;split <;> omega
    refine ⟨by split at hu <;> omega,by omega,hy,?_⟩
    unfold Chart.v at ht ⊢;unfold Reach at hv;omega
  rw [←run_add]
  exact ⟨rfl,end_v _ _ _,h.stop⟩

theorem prefix_length (z c : Bool) : (prefixWord z c).length=gap z+4 := by
  cases z <;> cases c <;> decide

theorem follows (h : Arc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    (hit : launch b out D m=true) :
    Done (run s (j+duration b.a)) (chart s j b.a) b i out := by
  obtain ⟨c,hc⟩ := h.left.word
  have ht : runLane b out D m c=true := by
    rw [launch,Bool.and_eq_true] at hit
    cases c
    · exact hit.1
    cases he : b.a
    · have hp : prefixWord b.a true=prefixWord b.a false := by
        simp only [prefixWord,he,Bool.false_eq_true,ite_false]
      rw [runLane,hp];exact hit.1
    exact Bool.or_eq_true_iff.mp hit.2 |>.resolve_left (by rw [he];decide)
  have hn : (prefixWord b.a c).length<duration b.a := by
    rw [prefix_length];cases b.a <;> decide
  rw [run_add]
  apply Ready.prefixed (of_arc h hs hw) hn (by rw [prefix_length];exact hc)
  refine ⟨duration b.a,1,D,0,0,m,begin_u _ _ _,hd,hl,hm,Nat.le_refl _,?_⟩
  have hh : face (chart s j b.a) (run s j).dir=0 := by
    simp [face,chart]
  rw [hh,prefix_length]
  exact ht

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Ready.step_or_jump
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Ready.scans
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Ready.prefixed
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.of_arc
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.follows
