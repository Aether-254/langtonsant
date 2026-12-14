import FoldComplete

/-!
# Finite preparation for a completed physical signature

Use any fuel at least the time of the last launch. Then every prior
excursion returns before the fuel is exhausted. No shift law is used.
All visits to the adjacent cut are preserved in their original order.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s u : State} {X Y : Int} {t a b r F : Nat} {is : List Nat}

private theorem returned_mirror (hf : Flight s X a r)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) (hF : r≤F) :
    (returned F u).pos.1<0 ∧ duration F u=r-(a+1) ∧
      Mirrors 0 (X,Y) (returned F u) (run s r) := by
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
  rw [returned_at (by omega : r-(a+1)≤F) hw hu]
  exact ⟨hw,duration_at (by omega) hw hu,hp⟩

private theorem physical_step (ha : Crossing X s a) (hb : Crossing X s b) (hab : a<b)
    (hz : ∀ j, a+1≤j → j<b → ¬Crossing X s j)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) (hF : b≤F) :
    (returned F u).pos.1<0 ∧
    Mirrors 0 (X,Y) (launch (returned F u).board (row s b-Y)) (run s (b+1)) ∧
    visits s (1+X) (b+1) = visits s (1+X) (a+1) ++
      (visits u 1 (duration F u)).map (·+Y) := by
  obtain ⟨r,hf,hr,hw⟩ := flight_between ha hb hab hz
  obtain ⟨hx,hd,hh⟩ := returned_mirror hf hm (Nat.le_trans hr hF)
  refine ⟨hx,mirror_launch hb ?_,?_⟩
  · intro p hp
    have hv : X≤(addPoint p (X,Y)).1 := by simp only [addPoint];omega
    rw [eastern_board_fixed (s:=s) (show r≤b+1 by omega) (fun j hj hj' => hw j hj (by omega)) hv]
    exact hh.2.2 p hp
  · have h₀ := hf.positive
    have hz' (j : Nat) (hj : r≤j) (hj' : j<b+1) : (run s j).pos.1<1+X := by
      have := hw j hj (by omega)
      omega
    rw [visits_still (by omega) hz',hd]
    exact mirror_visits hm (by omega) (fun j hj => hf.abroad j (by omega)) 1

private theorem physical_suffix (hl : LastEastCrossing s X (t-1)) (ht : 0<t)
    (ha : Crossing X s a) (ha' : a<t)
    (he : eastEntries X s t=eastEntries X s (a+1)++is)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) (hF : t≤F) :
    let ys := is.map (fun j => row s j-Y)
    Ready F u ys ∧ Mirrors 0 (X,Y) (rebuild F u ys) (run s t) ∧
      visits s (1+X) t = visits s (1+X) (a+1) ++ (past F 1 u ys).map (·+Y) := by
  dsimp only
  induction is generalizing a u with
  | nil =>
    have hj : t-1∈eastEntries X s t := mem_eastEntries.mpr ⟨by omega,hl.1⟩
    rw [he,List.append_nil,mem_eastEntries] at hj
    rw [show t=a+1 by omega,List.map_nil,past,List.map_nil,List.append_nil]
    exact ⟨trivial,hm,rfl⟩
  | cons b is ih =>
    obtain ⟨hab,hb',hb,hz,he'⟩ := next_entry (by omega) he
    obtain ⟨hw,hm',hv⟩ := physical_step ha hb hab hz hm (by omega : b≤F)
    obtain ⟨hr,hg,hp⟩ := ih hb hb' he' hm'
    rw [List.map_cons,Ready,rebuild,past,List.map_append,←List.append_assoc,←hv]
    exact ⟨⟨hw,hr⟩,hg,hp⟩

theorem Complete.prepare {l : List Int} (h : Complete s X Y l t) (hF : t≤F) :
    Settled F l ∧ Mirrors 0 (X,Y) (seed F l) (run s t) ∧
      visits s (1+X) t=(prior F l 1).map (·+Y) := by
  obtain ⟨a,is,he,ha,hi⟩ := h.unpack
  have he₀ : eastEntries X s t=eastEntries X s 0++a::is := he
  obtain ⟨_,ha',hc,hz,he'⟩ := next_entry (Nat.zero_le _) he₀
  have hx (j : Nat) (_ : 0≤j) (hj : j<a+1) : (run s j).pos.1<X :=
    west_in_gap (show (run s 0).pos.1<X from h.before) hz (Nat.zero_le _) (by omega)
  let B : Board := fun _ => false
  have hm₀ : Mirrors 0 (X,Y) (launch B 0) (run s (a+1)) := by
    have hm₁ : Mirrors 0 (X,Y) (launch B (row s a-Y)) (run s (a+1)) := by
      apply mirror_launch hc
      intro p hp
      have hr : X≤(addPoint p (X,Y)).1 := by simp only [addPoint];omega
      rw [eastern_board_fixed (Nat.zero_le (a+1)) hx hr,run_zero]
      exact h.white _ hr
    rwa [ha,Int.sub_self] at hm₁
  have hu := physical_suffix h.last h.positive hc ha' he' hm₀ hF
  have hv (j : Nat) (hj : 0≤j) (hj' : j<a+1) : (run s j).pos.1<1+X := by
    have := hx j hj hj'
    omega
  dsimp only at hu
  rw [hi,visits_still (Nat.zero_le _) hv,visits,List.nil_append] at hu
  exact hu

theorem Complete.reference {l : List Int} (h : Complete s X Y l t) (hF : t≤F) :
    Reference s t (X,Y) (seed F l) := by
  have hm := (h.prepare hF).2.1
  intro n
  have hu := mirror_from_source hm (show t≤t+n by omega) (fun _ hj _ => h.after hj)
  rw [show t+n-t=n by omega] at hu
  have hx := h.after (show t≤t+n by omega)
  have hp := congrArg Prod.fst hu.1
  simp only [addPoint] at hp
  refine ⟨hu,?_⟩
  rw [readColor,readColor,hu.1]
  exact hu.2.2 _ (by omega)

#print axioms Complete.prepare
#print axioms Complete.reference

end LangtonsAnt.FreshPieces.Fold
