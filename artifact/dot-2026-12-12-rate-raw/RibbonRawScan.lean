import RibbonRawJumps

/-!
# Terminal replay: the parity-only invariant suffices for every fork
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

variable {s : State} {f : Chart} {b : Batch} {i x y m u v n j k r : Nat}
  {next : Visit} {out : Finish}

theorem step_or_jump (h : Flight s f b n) (hn : 0<n)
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

theorem scans (h : Flight s f b n) (hn : 0<n) (hk : n≤k)
    (ha : Ready s f b i n (scan b out k)) :
    Done (run s n) f b i out := by
  induction k generalizing n s with
  | zero => omega
  | succ k ih =>
    rw [scan] at ha
    obtain ⟨j,q,hj,hq,hp⟩ := step_or_jump h hn ha
    rw [←hq,run_add]
    rw [Progress] at hp
    split at hp
    next he => subst q;exact hp
    next he => exact ih (h.drop hq) (by omega) (by omega) hp

theorem spare {l : List Bool} (h : Flight s f b n) (hn : l.length<n)
    (hw : Entry.reads s l.length=l)
    (ha : Ready s f b i n (insist b (scan b out (n-l.length+1)) l)) :
    Done (run s n) f b i out := by
  have hh : n-l.length+l.length=n := by omega
  have h' : Flight s f b (n-l.length+l.length) := hh.symm ▸ h
  have ha' : Ready s f b i (n-l.length+l.length) (insist b (scan b out (n-l.length+1)) l) :=
    by rw [hh];exact ha
  have ht := insisted (by omega) h' hw ha'
  have hv := scans (h.drop (by omega)) (by omega) (Nat.le_succ _) ht
  rwa [←run_add,show l.length+(n-l.length)=n by omega] at hv

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.step_or_jump
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.scans
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.spare
