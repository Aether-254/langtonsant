import BasinTierEdge

/-!
# Four consecutive heights after only three columns

The shelf proof is localized: no query in any of the three
launches uses the old nine-column reserve. The only rightmost
queries have relative first coordinate two.
-/
namespace LangtonsAnt.Basin.Lace

variable {s : State} {N t : Nat} {X Y : Int}
  {b : Board} {p : Point} {d : Direction} {c : Bool}

theorem tick (h : Log s N X Y t p d b) (he : X+3≤(run s N).pos.1)
    (hr : b p=c) (hm : p.1<3 := by decide) :
    Log s N X Y (t+1) (move p (turn c d)) (turn c d) (flip b p) :=
  Tier.tick h (by omega) hr

theorem dry_launch (hc : Clear s X) (he : X+3≤(run s N).pos.1)
    (hf : ¬Four s N X) (ht : t≤N)
    (hx : (run s t).pos=(X,Y)) (hd : (run s t).dir=.east)
    (hb : Shelf X (axisParity s) (run s t).board) :
    Return s N X (Shelf X (axisParity s)) t := by
  have hy : (X+Y+1)%2=axisParity s := by
    have h := east_parity (congrArg Prod.fst hx) hd
    simpa [hx] using h
  let b := view (run s t).board X Y
  have h0 : Log s N X Y t (0,0) .east b := start ht hx hd
  cases h : (run s t).board (X,Y) with
  | false =>
    have a : b (0,0)=false := by simp [b,view,vec,h]
    have z : b (0,-1)=false := by
      simpa [b,view,vec,Int.sub_eq_add_neg] using (hb.pair Y hy).trans h
    have h1 : Log s N X Y (t+1) (0,-1) .south (flip b (0,0)) := tick h0 he a
    have h2 : Log s N X Y (t+2) (-1,-1) .west (flip (flip b (0,0)) (0,-1)) :=
      tick h1 he (c:=false) (by simp [z])
    refine ⟨t+2,by omega,h2.time,h2.west (by decide),hb.first hy ?_⟩
    have kw := h2.write (a := (run s t).board) (u:=(0,0)) (v:=(0,-1)) (by
      intro q
      change _ = if q=(0,0) ∨ q=(0,-1) then true else b q
      by_cases i : q=(0,0)
      · simp [i,a]
      by_cases j : q=(0,-1)
      · simp [j,z]
      simp [i,j])
    simpa [vec,Int.sub_eq_add_neg] using kw
  | true =>
    obtain ⟨r,u⟩ := hb.hole hc ht hf hy h
    have a : b (0,0)=true := by simp [b,view,vec,h]
    have z : b (0,1)=false := by simp [b,view,vec,r]
    have h1 : Log s N X Y (t+1) (0,1) .north (flip b (0,0)) := tick h0 he a
    have h2 : Log s N X Y (t+2) (1,1) .east (flip (flip b (0,0)) (0,1)) :=
      tick h1 he (c:=false) (by simp [z])
    have d := hb.shelf Y hy
    cases e : (run s t).board (X+1,Y) with
    | false =>
      have a1 : b (1,0)=false := by simp [b,view,vec,e]
      have a2 : b (1,1)=false := by simp [b,view,vec,←d,e]
      have h3 : Log s N X Y (t+3) (1,0) .south (flip (flip (flip b (0,0)) (0,1)) (1,1)) :=
        tick h2 he (c:=false) (by simp [flip,a2])
      have h4 : Log s N X Y (t+4) (0,0) .west (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,0)) :=
        tick h3 he (c:=false) (by simp [flip,a1])
      have h5 : Log s N X Y (t+5) (0,1) .north (flip (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,0)) (0,0)) :=
        tick h4 he (c:=false) (by simp [flip,a])
      have h6 : Log s N X Y (t+6) (-1,1) .west (flip (flip (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,0)) (0,0)) (0,1)) :=
        tick h5 he (c:=true) (by simp [flip,z])
      refine ⟨t+6,by omega,h6.time,h6.west (by decide),hb.second hy h ?_⟩
      have kw := h6.write (a := (run s t).board) (u:=(1,0)) (v:=(1,1)) (by
        intro q
        change _ = if q=(1,0) ∨ q=(1,1) then true else b q
        by_cases i : q=(1,0)
        · simp [i,flip,a1]
        by_cases j : q=(1,1)
        · simp [j,flip,a2]
        by_cases k : q=(0,0)
        · simp [k,flip]
        by_cases l : q=(0,1)
        · simp [l,flip]
        simp [i,j,k,l,flip])
      simpa [vec] using kw
    | true =>
      have a2 : b (1,1)=true := by simp [b,view,vec,←d,e]
      have c1 : b (1,2)=false := by simp [b,view,vec,u]
      have c2 : b (2,2)=false := hb.rest _ (by dsimp [vec]; omega)
      have c3 : b (2,1)=false := hb.rest _ (by dsimp [vec]; omega)
      have h3 : Log s N X Y (t+3) (1,2) .north (flip (flip (flip b (0,0)) (0,1)) (1,1)) :=
        tick h2 he (c:=true) (by simp [flip,a2])
      have h4 : Log s N X Y (t+4) (2,2) .east (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,2)) :=
        tick h3 he (c:=false) (by simp [flip,c1])
      have h5 : Log s N X Y (t+5) (2,1) .south (flip (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,2)) (2,2)) :=
        tick h4 he (c:=false) (by simp [flip,c2])
      have h6 : Log s N X Y (t+6) (1,1) .west (flip (flip (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,2)) (2,2)) (2,1)) :=
        tick h5 he (c:=false) (by simp [flip,c3])
      have h7 : Log s N X Y (t+7) (1,2) .north (flip (flip (flip (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,2)) (2,2)) (2,1)) (1,1)) :=
        tick h6 he (c:=false) (by simp [flip,a2])
      have h8 : Log s N X Y (t+8) (0,2) .west (flip (flip (flip (flip (flip (flip (flip (flip b (0,0)) (0,1)) (1,1)) (1,2)) (2,2)) (2,1)) (1,1)) (1,2)) :=
        tick h7 he (c:=true) (by simp [flip,c1])
      exact False.elim (hf ⟨Y,ink_witness hc ht ((hb.pair Y hy).trans h),
        ink_witness hc ht h,Tier.mark h1 (by omega) rfl,Tier.mark h8 (by omega) rfl⟩)

theorem four (hs : s.pos.1<X) (hc : Clear s X) (he : X+3≤(run s N).pos.1) :
    Four s N X := by
  apply Classical.byContradiction
  intro hf
  apply Tier.sweep (N:=N) hs (by omega) (Shelf X (axisParity s))
  · refine ⟨?_,?_,?_,?_⟩
    · intro z _
      exact (hc _ (by dsimp; omega)).trans (hc _ (by dsimp; omega)).symm
    · intro z _
      exact (hc _ (by dsimp; omega)).trans (hc _ (by dsimp; omega)).symm
    · intro z _ h
      rw [hc (X+1,z) (by dsimp; omega)] at h
      contradiction
    · exact fun p hp => hc p (by omega)
  · exact fun _ _ h => h.congr
  · exact fun _ ht hx hd hb => dry_launch hc he hf ht (Prod.ext hx rfl) hd hb

end LangtonsAnt.Basin.Lace
