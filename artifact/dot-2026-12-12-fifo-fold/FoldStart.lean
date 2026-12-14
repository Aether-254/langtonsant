import FoldWalk

/-!
# The actual launch heights pass the folded test

This gives a necessary condition, not a converse. Only the columns
inside the chosen block must initially be white. The horizontal
displacement need not be three, and the transverse component is free.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip EastExcursionReplay

variable {s : State} {T P a e n : Nat} {v : Point} {X : Int}

theorem Panel.first (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    ∃ a, a≤e ∧ Crossing X s a ∧ ∀ i≤a, (run s i).pos.1<X := by
  obtain ⟨i,hi,hx,hmin⟩ := least_witness (fun i => X≤(run s i).pos.1) (e+1) hl.1.2
  have hi' : i≠0 := by intro hi;subst i;exact Int.not_le_of_gt (h.far 0 (Nat.zero_le _)) hx
  obtain ⟨a,rfl⟩ : ∃ a, i=a+1 := ⟨i-1,by omega⟩
  exact ⟨a,by omega,⟨hmin a (by omega),hx⟩,fun j hj => Int.lt_of_not_ge (hmin _ (by omega))⟩

theorem Panel.start (h : Panel s T P v 0) (hl : LastEastCrossing s 0 e)
    (hw : ∀ p : Point, 0≤p.1 ∧ p.1<v.1 → s.board p=false)
    (ha : a≤e) (hc : Crossing 0 s a) (hfirst : ∀ i≤a, (run s i).pos.1<0)
    (hy : row s a=0) :
    ∃ l, eastEntries 0 s (e+1+P)=a::l ∧ test v P (l.map (row s))=true := by
  have hp := h.period
  have hm := h.advance
  have hnil (R : Int) (hr : 0≤R) : eastEntries R s a=[] := by
    have hh := entries_flat (s:=s) (X:=R) (Nat.zero_le a) (fun j _ hj he =>
      Int.not_le_of_gt (Int.lt_of_lt_of_le (hfirst (j+1) (by omega)) hr) he.2)
    exact hh
  have hs : eastEntries 0 s (a+1)=[a] := by rw [entries_enter hc,hnil 0 (Int.le_refl _)];rfl
  have hc₀ : Cursor s v (a+1) a [] := by
    refine ⟨hc,by omega,fun j hj hj' => ?_,[],.nil,?_⟩
    · rw [show j=a+1 by omega];exact hc.2
    · have hh := h.push hc
      rw [Int.zero_add] at hh
      rw [hh,pending,hnil 0 (Int.le_refl _),hnil _ (Int.le_of_lt hm)]
      rfl
  have hg : Gap s v.1 0 (a+1) :=
    ⟨Nat.zero_le _,fun j _ hj he => Int.not_le_of_gt (hfirst j (by omega)) he.1⟩
  have hb : agrees v.1 (fun _ => false) (run s (a+1)) :=
    agrees.gap (show agrees v.1 (fun _ => false) (run s 0) from fun p hx => (hw p hx).symm) hg
  have p₀ : (run s (a+1)).pos=(0,0) := by
    have hx := congrArg Prod.fst (crossing_pose hc).1
    exact Prod.ext hx hy
  have hd := (crossing_pose hc).2
  have even := h.pair_count hl
  have hn : (tape s 0 v.1 (a+1)).length+2*(P/2)=P := by
    rw [hg.tape_fixed]
    change 0+2*(P/2)=P
    omega
  obtain ⟨l,hl',ht⟩ := h.walk hl hc₀ (by omega) (by rw [p₀];exact ⟨Int.le_refl _,hm⟩)
    (by rw [hd];rfl) hb hn
  refine ⟨l,by rw [hl',hs,List.singleton_append],?_⟩
  rw [test,Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨hm,by omega⟩,by simpa only [frame,p₀,hd,hy] using ht⟩

def recenter (s : State) (X Y : Int) : State := translate (-X,-Y) s

theorem recenter_pos (s : State) (X Y : Int) (n : Nat) :
    (run (recenter s X Y) n).pos=((run s n).pos.1-X,(run s n).pos.2-Y) := by
  rw [recenter,translate_run]
  simp only [translate,addPoint,Prod.mk.injEq]
  omega

theorem recenter_crossing (s : State) (X Y : Int) (n : Nat) :
    Crossing 0 (recenter s X Y) n ↔ Crossing X s n := by
  simp only [Crossing,East,recenter_pos]
  omega

theorem recenter_entries (s : State) (X Y : Int) (n : Nat) :
    eastEntries 0 (recenter s X Y) n=eastEntries X s n := by
  unfold eastEntries
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  simp only [recenter_pos]
  omega

theorem Panel.replay (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hw : ∀ p : Point, X≤p.1 ∧ p.1<X+v.1 → s.board p=false) :
    ∃ a l, eastEntries X s (e+1+P)=a::l ∧
      test v P (l.map (fun i => row s i-row s a))=true := by
  obtain ⟨a,ha,hc,hfirst⟩ := h.first hl
  let Y := row s a
  let u := recenter s X Y
  have hu : Panel u T P v 0 := by
    refine ⟨h.shift.translate (-X,-Y),h.advance,h.period,?_⟩
    intro j hj
    have := h.far j hj
    simp only [u,recenter_pos]
    omega
  have hlast : LastEastCrossing u 0 e := by
    refine ⟨(recenter_crossing s X Y e).2 hl.1,?_⟩
    intro i hi
    have hx := hl.2 i hi
    simp only [u,East,recenter_pos] at hx ⊢
    omega
  have hw' (p : Point) (hp : 0≤p.1 ∧ p.1<v.1) : u.board p=false := by
    exact hw (subPoint p (-X,-Y)) (by simp only [subPoint];omega)
  have hfirst' (i : Nat) (hi : i≤a) : (run u i).pos.1<0 := by
    have := hfirst i hi
    simp only [u,recenter_pos];omega
  have hy (i : Nat) : row u i=row s i-row s a := by
    simp only [row,u,recenter_pos,Y]
  obtain ⟨l,hl',ht⟩ := hu.start hlast hw' ha ((recenter_crossing s X Y a).2 hc)
    hfirst' (by rw [hy];omega)
  refine ⟨a,l,?_,?_⟩
  · exact (recenter_entries s X Y _).symm.trans hl'
  · rw [show (fun i => row s i-row s a)=row u from funext (fun i => (hy i).symm)]
    exact ht

#print axioms Panel.start
#print axioms Panel.replay

end LangtonsAnt.FreshPieces.Fold
