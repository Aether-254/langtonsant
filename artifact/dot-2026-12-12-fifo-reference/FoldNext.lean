import FoldExact

/-!
# Physical gaps between successive launches

The unconsumed suffix of the exact entry list determines the first
next crossing. Until then there are no east entries. In particular
the board on the eastern half-plane is unchanged between a return
and the following launch.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {i j r n a b : Nat} {X : Int} {l : List Nat}

theorem next_entry (hi : i≤n)
    (he : eastEntries X s n=eastEntries X s i++b::l) :
    i≤b ∧ b<n ∧ Crossing X s b ∧ (∀ j, i≤j → j<b → ¬Crossing X s j) ∧
      eastEntries X s n=eastEntries X s (b+1)++l := by
  have hex : ∃ j, i≤j ∧ j<n ∧ Crossing X s j := by
    apply Classical.byContradiction
    intro hn
    have hx := entries_flat (s:=s) (X:=X) hi
      (fun j hj hj' hc => hn ⟨j,hj,hj',hc⟩)
    rw [hx] at he
    have hv := congrArg List.length he
    rw [List.length_append,List.length_cons] at hv
    omega
  obtain ⟨j,hj⟩ := hex
  obtain ⟨k,_,⟨hk,hk',hc⟩,hmin⟩ := least_witness
    (fun x => i≤x ∧ x<n ∧ Crossing X s x) j hj
  have hz (t : Nat) (ht : i≤t) (ht' : t<k) : ¬Crossing X s t :=
    fun h => hmin t ht' ⟨ht,by omega,h⟩
  obtain ⟨xs,hxs⟩ := entries_tail (s:=s) (X:=X) (show k+1≤n by omega)
  have hu := hxs
  rw [entries_enter hc,entries_flat hk hz,List.append_assoc,List.singleton_append] at hu
  obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_cancel_left (he.symm.trans hu))
  exact ⟨hk,hk',hc,hz,hxs⟩

theorem west_in_gap (hx : (run s i).pos.1<X)
    (hz : ∀ j, i≤j → j<b → ¬Crossing X s j)
    (hi : i≤n) (hb : n≤b) : (run s n).pos.1<X := by
  induction n with
  | zero => rwa [show 0=i by omega]
  | succ n ih =>
    by_cases he : n+1=i
    · rwa [he]
    have hw := ih (by omega) (by omega)
    exact Int.lt_of_not_ge (fun h => hz n (by omega) (by omega) ⟨Int.not_le_of_gt hw,h⟩)

theorem eastern_board_fixed (hi : i≤n) (hw : ∀ j, i≤j → j<n → (run s j).pos.1<X)
    {p : Point} (hp : X≤p.1) :
    (run s n).board p=(run s i).board p := by
  induction n with
  | zero => rw [show i=0 by omega]
  | succ n ih =>
    by_cases he : n+1=i
    · rw [he]
    have hx := hw n (by omega) (by omega)
    change flip (run s n).board (run s n).pos p=_
    rw [flip_other _ (show p≠(run s n).pos by intro h;rw [h] at hp;omega)]
    exact ih (by omega) (fun j hj hj' => hw j hj (by omega))

theorem flight_between (ha : Crossing X s a) (hb : Crossing X s b) (hab : a<b)
    (hz : ∀ j, a+1≤j → j<b → ¬Crossing X s j) :
    ∃ r, Flight s X a r ∧ r≤b ∧ ∀ j, r≤j → j≤b → (run s j).pos.1<X := by
  rcases launch_dichotomy ha with hl|⟨r,hf⟩
  · exact (hb.1 (hl.2 b hab)).elim
  have := hf.positive
  refine ⟨r,hf,hf.before_next hb hab,?_⟩
  intro j h₀ h₁
  exact west_in_gap hf.back (fun t ht => hz t (by omega)) h₀ h₁

#print axioms next_entry
#print axioms eastern_board_fixed
#print axioms flight_between

end LangtonsAnt.FreshPieces.Fold
