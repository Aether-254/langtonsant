import FoldNext

/-!
# Recovering the board of the final physical launch

A reset in the seed builder mirrors the next actual entry: the true
excursion returns before its P-step timeout, and subsequent western
work cannot alter the eastern board. No success of the FIFO test is
used in this reconstruction.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s u : State} {a b i r n T P e : Nat} {X Y : Int} {v : Point}
  {l : List Nat} {B : Board}

theorem mirror_from_source (hm : Mirrors 0 v u (run s i))
    (hi : i≤n) (hx : ∀ j, i≤j → j<n → v.1≤(run s j).pos.1) :
    Mirrors 0 v (run u (n-i)) (run s n) := by
  induction n with
  | zero => rw [show i=0 by omega] at hm ⊢;exact hm
  | succ n ih =>
    by_cases he : n+1=i
    · rw [he,Nat.sub_self,run_zero];exact hm
    have hp := ih (by omega) (fun j hj hj' => hx j hj (by omega))
    have hh := congrArg Prod.fst hp.1
    simp only [addPoint] at hh
    have ht := hx n (by omega) (by omega)
    rw [show n+1-i=n-i+1 by omega]
    exact hp.after_step (by omega)

theorem Panel.return_board (h : Panel s T P v X) (hf : Flight s X a r)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) :
    ∀ p : Point, 0≤p.1 →
      (run s r).board (addPoint p (X,Y))=(returned P u).board p := by
  have ht : T≤a+1 := Nat.le_of_not_lt
    (fun hh => Int.not_le_of_gt (h.far _ (by omega)) hf.enter.2)
  have hs := east_return_shorter_than_period h.shift h.advance h.period ht X hf.back
    (fun j hj => hf.abroad j (by omega))
  have hr := hf.positive
  have hm' (n : Nat) (hn : a+1≤n) (hn' : n≤r) :
      Mirrors 0 (X,Y) (run u (n-(a+1))) (run s n) :=
    mirror_from_source hm hn (fun j hj hj' => hf.abroad j (by omega) (by omega))
  have hp := hm' r (by omega) (Nat.le_refl _)
  have hw : (run u (r-(a+1))).pos.1<0 := by
    have he := congrArg Prod.fst hp.1
    simp only [addPoint] at he
    have := hf.back
    omega
  have hu (j : Nat) (hj : j<r-(a+1)) : 0≤(run u j).pos.1 := by
    have he := congrArg Prod.fst (hm' (a+1+j) (by omega) (by omega)).1
    rw [show a+1+j-(a+1)=j by omega] at he
    simp only [addPoint] at he
    have := hf.abroad (a+1+j) (by omega) (by omega)
    omega
  rw [returned_at (by omega : r-(a+1)≤P) hw hu]
  exact hp.2.2

theorem mirror_launch (hc : Crossing X s b)
    (hb : ∀ p : Point, 0≤p.1 → (run s (b+1)).board (addPoint p (X,Y))=B p) :
    Mirrors 0 (X,Y) (launch B (row s b-Y)) (run s (b+1)) := by
  refine ⟨?_,(crossing_pose hc).2,hb⟩
  have hh := congrArg Prod.fst (crossing_pose hc).1
  apply Prod.ext <;> simp only [addPoint,launch,row] at * <;> omega

theorem Panel.relaunch (h : Panel s T P v X)
    (ha : Crossing X s a) (hb : Crossing X s b) (hab : a<b)
    (hz : ∀ j, a+1≤j → j<b → ¬Crossing X s j)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) :
    Mirrors 0 (X,Y) (launch (returned P u).board (row s b-Y)) (run s (b+1)) := by
  obtain ⟨r,hf,hr,hw⟩ := flight_between ha hb hab hz
  refine mirror_launch hb ?_
  intro p hp
  have hx : X≤(addPoint p (X,Y)).1 := by simp only [addPoint];omega
  rw [eastern_board_fixed (s:=s) (show r≤b+1 by omega) (fun j hj hj' => hw j hj (by omega)) hx]
  exact h.return_board hf hm p hp

theorem Panel.restore (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (ha : Crossing X s a)
    (he : eastEntries X s (e+1+P)=eastEntries X s (a+1)++l)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) :
    Mirrors 0 (X,Y) (rebuild P u (l.map (fun j => row s j-Y))) (run s (e+1)) := by
  induction l generalizing a u with
  | nil =>
    have hi : a≤e := Nat.le_of_not_lt (fun h' => ha.1 (hl.2 a h'))
    have hj : e∈eastEntries X s (e+1+P) := mem_eastEntries.mpr ⟨by omega,hl.1⟩
    rw [he,List.append_nil,mem_eastEntries] at hj
    rw [show e=a by omega]
    exact hm
  | cons b l ih =>
    have hi : a≤e := Nat.le_of_not_lt (fun h' => ha.1 (hl.2 a h'))
    obtain ⟨hab,_,hb,hz,he'⟩ := next_entry (by omega) he
    rw [List.map_cons,rebuild]
    exact ih hb he' (h.relaunch ha hb hab hz hm)

#print axioms mirror_from_source
#print axioms Panel.return_board
#print axioms Panel.relaunch
#print axioms Panel.restore

end LangtonsAnt.FreshPieces.Fold
