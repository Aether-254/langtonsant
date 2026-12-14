import FoldWordClass

/-!
# Reconstructing arrivals at adjacent and deeper columns

The seed construction runs mirror real excursions. They also preserve
the ordered arrival lists at every deeper cut. This records the
chronology before the final physical launch, which is not part of the
seed's future.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s u : State} {X Y Z : Int} {v : Point} {a b T P r n i : Nat}

theorem visits_still (hi : i≤n) (hw : ∀ j, i≤j → j<n → (run s j).pos.1<X) :
    visits s X n=visits s X i := by
  induction n with
  | zero => rw [show i=0 by omega]
  | succ n ih =>
    by_cases he : n+1=i
    · rw [he]
    rw [visits,stamp_off (hw n (by omega) (by omega)),List.append_nil]
    exact ih (by omega) (fun j hj hj' => hw j hj (by omega))

theorem mirror_visits (hm : Mirrors 0 (X,Y) u (run s i)) (hi : i≤n)
    (hx : ∀ j, i≤j → j<n → X≤(run s j).pos.1) (Z : Int) :
    visits s (Z+X) n=visits s (Z+X) i ++ (visits u Z (n-i)).map (·+Y) := by
  have he : visits s (Z+X) n =
      visits s (Z+X) i ++ visits (run s i) (Z+X) (n-i) := by
    have hh := visits_add s (Z+X) i (n-i)
    rwa [show i+(n-i)=n by omega] at hh
  rw [he]
  congr 1
  apply visits_shift u _ (X,Y) Z
  intro j hj
  have hh := mirror_from_source hm (show i≤i+j by omega)
    (fun k hk hk' => hx k hk (by omega))
  rw [show i+j-i=j by omega,run_add] at hh
  exact ⟨hh.1,hh.2.1⟩

theorem Panel.return_time (h : Panel s T P v X) (hf : Flight s X a r)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) : duration P u=r-(a+1) := by
  have ht : T≤a+1 := Nat.le_of_not_lt
    (fun hh => Int.not_le_of_gt (h.far _ (by omega)) hf.enter.2)
  have hs := east_return_shorter_than_period h.shift h.advance h.period ht X hf.back
    (fun j hj => hf.abroad j (by omega))
  have hr := hf.positive
  have hm' (n : Nat) (hn : a+1≤n) (hn' : n≤r) :
      (run s n).pos.1=(run u (n-(a+1))).pos.1+X :=
    congrArg Prod.fst (mirror_from_source hm hn
      (fun j hj hj' => hf.abroad j (by omega) (by omega))).1
  apply duration_at (by omega)
  · have := hm' r (by omega) (Nat.le_refl _)
    have := hf.back
    omega
  · intro j hj
    have he := hm' (a+1+j) (by omega) (by omega)
    rw [show a+1+j-(a+1)=j by omega] at he
    have := hf.abroad (a+1+j) (by omega) (by omega)
    omega

theorem Panel.visits_between (h : Panel s T P v X)
    (ha : Crossing X s a) (hb : Crossing X s b) (hab : a<b)
    (hz : ∀ j, a+1≤j → j<b → ¬Crossing X s j)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) (hZ : 0≤Z) :
    visits s (Z+X) (b+1) = visits s (Z+X) (a+1) ++
      (visits u Z (duration P u)).map (·+Y) := by
  obtain ⟨r,hf,hr,hw⟩ := flight_between ha hb hab hz
  have hleft := hf.positive
  have hz' (j : Nat) (hj : r≤j) (hj' : j<b+1) : (run s j).pos.1<Z+X := by
    have := hw j hj (by omega)
    omega
  rw [visits_still (by omega) hz',h.return_time hf hm]
  exact mirror_visits hm (by omega) (fun j hj => hf.abroad j (by omega)) Z

#print axioms mirror_visits
#print axioms Panel.return_time
#print axioms Panel.visits_between

end LangtonsAnt.FreshPieces.Fold
