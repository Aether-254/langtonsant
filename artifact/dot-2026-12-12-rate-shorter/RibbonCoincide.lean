import RibbonReset

/-!
# Complete synchronization after a horizontal contact

One aligned record at a later epoch, together with sufficient
width on this axis, controls every future horizontal record.
The board need not have finite support.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry
variable {s : State} {T P t k : Nat} {a b : Int} {v : Point}

theorem east_matches (h : HighwayFrom s T P v) (hp : 0<P) (ht : T≤t+1)
    (hw : (P+3)/4≤width s a b t+1)
    (he : eastEnd s b t<(run s (t+1)).pos.1)
    (hl : newColumn s a b (t+P*k)=true) {j : Nat} (hj : t<j) :
    newColumn s a b j=newColumn s a b (j+P*k) := by
  by_cases hk : k=0
  · simp [hk]
  have hm : 0≤v.1 := by
    have hx := (head s a b (t+1)).2
    have hy := (edges_mono s a b (i:=t+1) (j:=t+1+P*k) (by omega)).2
    rw [leader_jump h ht he hl,(jump h ht k).1] at hy
    by_cases hv : v.1<0
    · have := Int.mul_neg_of_pos_of_neg (show (0:Int)<↑k by omega) hv
      omega
    omega
  have hh (i : Nat) (hi : t<i) : westEnd s a i≤(run s (i+1)).pos.1 := by
    have hx := (edges_mono s a b (show t≤i by omega)).1
    have hy := setback h hp hm ht (i-t)
    rw [show t+1+(i-t)=i+1 by omega] at hy
    have := head s a b t
    unfold width at hw
    omega
  have hx := hh j hj
  have hy := hh (j+P*k) (by omega)
  have hz := edge_jump h ht he hl (j-(t+1))
  rw [show t+1+(j-(t+1))=j by omega] at hz
  have ht' := (jump h (t:=j+1) (by omega) k).1
  rw [show j+1+P*k=j+P*k+1 by omega] at ht'
  apply Bool.eq_iff_iff.mpr
  rw [newColumn,newColumn,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem column_matches (h : HighwayFrom s T P v) (hp : 0<P) (ht : T≤t+1)
    (hw : (P+3)/4≤width s a b t+1)
    (he : newColumn s a b t=true) (hl : newColumn s a b (t+P*k)=true)
    {j : Nat} (hj : t<j) : newColumn s a b j=newColumn s a b (j+P*k) := by
  rw [newColumn,decide_eq_true_eq] at he
  rcases he with hw'|he'
  · rw [←turn_record s a b j,←turn_record s a b (j+P*k)]
    apply east_matches (h.rotate .south) hp ht _ _ _ hj
    · rw [width,(turn_end s a b t).1,(turn_end s a b t).2]
      unfold width at hw
      omega
    · rw [(turn_end s a b t).1,rotate_run]
      change _< -(run s (t+1)).pos.1
      omega
    rw [turn_record]
    exact hl
  exact east_matches h hp ht hw he' hl hj

theorem record_matches {c d : Int} {j : Nat}
    (h : HighwayFrom s T P v) (hp : 0<P)
    (hu : ∃ t<j, T≤t+1 ∧ (P+3)/4≤width s a b t+1 ∧
      newColumn s a b t=true ∧ newColumn s a b (t+P*k)=true)
    (hw : ∃ t<j, T≤t+1 ∧ (P+3)/4≤width (rotateState .east s) c d t+1 ∧
      newColumn (rotateState .east s) c d t=true ∧
      newColumn (rotateState .east s) c d (t+P*k)=true) :
    record s a b c d j=record s a b c d (j+P*k) := by
  obtain ⟨x,hx,ht,hb,hc,hl⟩ := hu
  obtain ⟨y,hy,ht',hb',hc',hl'⟩ := hw
  rw [record,record,column_matches h hp ht hb hc hl hx,
    column_matches (h.rotate .east) hp ht' hb' hc' hl' hy]

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.east_matches
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.column_matches
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.record_matches
