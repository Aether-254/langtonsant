import FoldWestern

/-!
# Exact reset fuel at a physical snapshot

A bound on reset fuel is equivalent to a bound on the durations
of the physical right excursions that have already returned. No
condition is imposed on the current, possibly unfinished, launch.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s u : State} {X Y : Int} {F a b r t : Nat} {is : List Nat} {l : List Int}

theorem Flight.return_iff (hf : Flight s X a r)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) :
    ((returned F u).pos.1<0 ↔ r-(a+1)≤F) ∧
    (r-(a+1)≤F → Mirrors 0 (X,Y) (returned F u) (run s r)) := by
  have ht := hf.positive
  have hh (i : Nat) (hi : a+1≤i) (hi' : i≤r) :
      Mirrors 0 (X,Y) (run u (i-(a+1))) (run s i) :=
    mirror_from_source hm hi (fun j hj hj' => hf.abroad j (by omega) (by omega))
  have hr := hh r (by omega) (Nat.le_refl _)
  have hw : (run u (r-(a+1))).pos.1<0 := by
    have hx := congrArg Prod.fst hr.1
    simp only [addPoint] at hx
    have := hf.back
    omega
  have hi (j : Nat) (hj : j<r-(a+1)) : 0≤(run u j).pos.1 := by
    have hx := congrArg Prod.fst (hh (a+1+j) (by omega) (by omega)).1
    rw [show a+1+j-(a+1)=j by omega] at hx
    simp only [addPoint] at hx
    have := hf.abroad (a+1+j) (by omega) (by omega)
    omega
  refine ⟨⟨?_,fun h => by rw [returned_at h hw hi];exact hw⟩,?_⟩
  · intro h
    obtain ⟨ht,he,_⟩ := duration_valid F u
    rw [he] at h
    exact Nat.le_of_not_gt (fun hg => Int.not_lt_of_ge (hi _ (by omega)) h)
  intro h
  rw [returned_at h hw hi];exact hr

private theorem suffix (ht : Crossing X s (t-1)) (ha : Crossing X s a) (hat : a<t)
    (he : eastEntries X s t=eastEntries X s (a+1)++is)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) :
    Ready F u (is.map (fun j => row s j-Y)) ↔
      ∀ b r, a≤b → Flight s X b r → r≤t → r-(b+1)≤F := by
  induction is generalizing a u with
  | nil =>
    have hx : t-1∈eastEntries X s t := mem_eastEntries.mpr ⟨by omega,ht⟩
    rw [he,List.append_nil,mem_eastEntries] at hx
    exact ⟨fun _ _ _ _ hf _ => by have := hf.positive;omega,fun _ => trivial⟩
  | cons b is ih =>
    obtain ⟨hab,hbt,hb,hz,he'⟩ := next_entry (by omega) he
    obtain ⟨r,hf,hr,hw⟩ := flight_between ha hb hab hz
    obtain ⟨hu,hv⟩ := hf.return_iff (F:=F) hm
    have hh (hg : r-(a+1)≤F) :
        Mirrors 0 (X,Y) (launch (returned F u).board (row s b-Y)) (run s (b+1)) := by
      apply mirror_launch hb
      intro p hp
      have hx : X≤(addPoint p (X,Y)).1 := by simp only [addPoint];omega
      rw [eastern_board_fixed (s:=s) (show r≤b+1 by omega)
        (fun i hi hi' => hw i hi (by omega)) hx]
      exact (hv hg).2.2 p hp
    rw [List.map_cons,Ready,hu]
    constructor
    · rintro ⟨hg,hg'⟩ i k hle hi hk
      by_cases hx : a=i
      · subst i
        rwa [←hf.unique hi]
      have hm : b≤i := Nat.le_of_not_gt (fun h => hz i (by omega) h hi.enter)
      exact (ih hb hbt he' (hh hg)).mp hg' i k hm hi hk
    intro h
    have hg := h a r (Nat.le_refl _) hf (by omega)
    exact ⟨hg,(ih hb hbt he' (hh hg)).mpr (fun i k hi => h i k (by omega))⟩

theorem Snapshot.settled_iff (h : Snapshot s X Y l t) :
    Settled F l ↔ ∀ a r, Flight s X a r → r≤t → r-(a+1)≤F := by
  have hm : t-1∈eastEntries X s t := mem_eastEntries.mpr
    ⟨by have := h.positive;omega,h.enter⟩
  cases he : eastEntries X s t with
  | nil => rw [he] at hm;contradiction
  | cons a is =>
    have hu := h.list
    rw [he,List.map_cons,heights,List.map_cons,Int.zero_add] at hu
    obtain ⟨ha,hi⟩ := List.cons.inj hu
    have hh := congrArg (List.map (fun y => y-Y)) hi
    simp only [List.map_map,Function.comp_def,Int.add_sub_cancel,List.map_id'] at hh
    have he₀ : eastEntries X s t=eastEntries X s 0++a::is := he
    obtain ⟨_,hat,hc,hz,he'⟩ := next_entry (Nat.zero_le _) he₀
    have hx (j : Nat) (_ : 0≤j) (hj : j<a+1) : (run s j).pos.1<X :=
      west_in_gap (show (run s 0).pos.1<X from h.before) hz (Nat.zero_le _) (by omega)
    have hp : Mirrors 0 (X,Y) (launch (fun _ => false) (row s a-Y)) (run s (a+1)) := by
      apply mirror_launch hc
      intro p hp
      have hr : X≤(addPoint p (X,Y)).1 := by simp only [addPoint];omega
      rw [eastern_board_fixed (Nat.zero_le (a+1)) hx hr,run_zero]
      exact h.white _ hr
    rw [ha,Int.sub_self] at hp
    rw [Settled,←hh,suffix h.enter hc hat he' hp]
    constructor
    · intro h₀ i r hf
      exact h₀ i r (Nat.le_of_not_gt (fun hj => hz i (Nat.zero_le _) hj hf.enter)) hf
    exact fun h₀ i r _ => h₀ i r

theorem Complete.settled_iff (h : Complete s X Y l t) :
    Settled F l ↔ ∀ a r, Flight s X a r → r-(a+1)≤F := by
  rw [h.snapshot.settled_iff]
  constructor
  · intro hv a r hf
    exact hv a r hf (Nat.le_of_not_gt (fun hg =>
      Int.not_lt_of_ge (h.after (by omega)) hf.back))
  exact fun hv a r hf _ => hv a r hf

#print axioms Flight.return_iff
#print axioms Snapshot.settled_iff
#print axioms Complete.settled_iff

end LangtonsAnt.FreshPieces.Fold
