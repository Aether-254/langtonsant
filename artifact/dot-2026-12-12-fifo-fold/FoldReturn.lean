import FoldQueue

/-!
# Replacing a right-hand excursion with its completed source

A call at the right cut either ends the projected tape or replays an
already completed excursion from the left cut. Its precise landing
pose and its duration are read from that source. There are no hidden
queue operations between the call and its landing.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

structure Flight (s : State) (X : Int) (i r : Nat) : Prop where
  enter : Crossing X s i
  positive : i+1<r
  abroad : ∀ t, i<t → t<r → X≤(run s t).pos.1
  back : (run s r).pos.1<X

variable {s : State} {T P i b e r a : Nat} {v : Point} {X R : Int}

theorem Flight.landing (h : Flight s X i r) :
    (run s r).pos.1=X-1 ∧ (run s r).dir=.west := by
  have hr := h.positive
  have hx := h.abroad (r-1) (by omega) (by omega)
  have hy := h.back
  have he : (run s r).pos=move (run s (r-1)).pos (run s r).dir := by
    have hm : (run s (r-1+1)).pos=move (run s (r-1)).pos (run s (r-1+1)).dir := rfl
    rwa [show r-1+1=r by omega] at hm
  have hz := congrArg Prod.fst he
  cases hd : (run s r).dir <;> simp only [hd,move] at hz <;> constructor <;> first | rfl | omega

theorem Flight.unique {r' : Nat} (h : Flight s X i r) (h' : Flight s X i r') : r=r' := by
  have ha := h.positive
  have hb := h'.positive
  by_cases hl : r<r'
  · exact (Int.not_le_of_gt h.back (h'.abroad r (by omega) hl)).elim
  by_cases hr : r'<r
  · exact (Int.not_le_of_gt h'.back (h.abroad r' (by omega) hr)).elim
  omega

theorem Flight.before_next (h : Flight s X i r) (hc : Crossing X s a) (hi : i<a) : r≤a :=
  Nat.le_of_not_lt (fun ha => hc.1 (h.abroad a hi ha))

theorem launch_dichotomy (hc : Crossing X s i) :
    LastEastCrossing s X i ∨ ∃ r, Flight s X i r := by
  by_cases hh : ∀ t, i<t → East X (run s t)
  · exact .inl ⟨hc,hh⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hh
  have hj' : i<j ∧ ¬ East X (run s j) := by
    by_cases h : i<j
    · exact ⟨h,fun hq => hj (fun _ => hq)⟩
    exact (hj (fun h' => (h h').elim)).elim
  obtain ⟨r,_,⟨hr,hw⟩,hmin⟩ := least_witness
    (fun t => i<t ∧ ¬ East X (run s t)) j hj'
  have he : r≠i+1 := fun h => hw (h.symm ▸ hc.2)
  exact .inr ⟨r,hc,by omega,fun t ht ht' =>
    Classical.byContradiction (fun hn => hmin t ht' ⟨ht,hn⟩),Int.lt_of_not_ge hw⟩

theorem Panel.lift_flight (h : Panel s T P v X) (hi : T≤i)
    (hf : Flight s X i r) : Flight s (X+v.1) (i+P) (r+P) := by
  have ht := hf.positive
  refine ⟨h.lift_launch hf.enter,by omega,?_,?_⟩
  · intro j hj hj'
    have hx := hf.abroad (j-P) (by omega) (by omega)
    have hy := congrArg Prod.fst (h.shift (j-P) (by omega)).1
    change (run s (j-P+P)).pos.1=(run s (j-P)).pos.1+v.1 at hy
    rw [show j-P+P=j by omega] at hy
    omega
  · have hx := hf.back
    have hy := congrArg Prod.fst (h.shift r (by omega)).1
    change (run s (r+P)).pos.1=(run s r).pos.1+v.1 at hy
    omega

theorem Flight.pending_fixed (hf : Flight s R b r) (hm : X≤R) :
    pending s X R r=pending s X R (b+1) := by
  have ht := hf.positive
  have hfix (Y : Int) (hy : Y≤R) : eastEntries Y s r=eastEntries Y s (b+1) :=
    entries_flat (by omega) (fun j hj hj' hc => hc.1
      (Int.le_trans hy (hf.abroad j (by omega) hj')))
  rw [pending,pending,hfix X hm,hfix R (Int.le_refl _)]

/-- All the data needed to skip a returning excursion at the right
cut. The omitted interval is `[b+1,r+P)`; the landing at `r+P` is kept. -/
structure Jump (s : State) (X : Int) (v : Point) (P b i r : Nat) : Prop where
  source : Flight s X i r
  launch : b=i+P
  completed : r<b
  target : Flight s (X+v.1) b (r+P)
  origin : (run s (b+1)).pos=addPoint (run s (i+1)).pos v
  landing : (run s (r+P)).pos=(X+v.1-1,(run s r).pos.2+v.2) ∧ (run s (r+P)).dir=.west
  duration : r+P-(b+1)=r-(i+1)
  fifo : pending s X (X+v.1) b=i::pending s X (X+v.1) (r+P)

theorem Panel.resolve (h : Panel s T P v X) (hb : Crossing (X+v.1) s b) :
    (∃ i, LastEastCrossing s X i ∧ b=i+P ∧ LastEastCrossing s (X+v.1) b ∧
      pending s X (X+v.1) b=[i] ∧ pending s X (X+v.1) (b+1)=[]) ∨
    ∃ i r, Jump s X v P b i r := by
  obtain ⟨i,l,hi,he,hc,h₁,h₂,h₃⟩ := h.pop hb
  have hm := h.advance
  rcases launch_dichotomy hc with hs|⟨r,hf⟩
  · left
    have hp := h.period
    have hx : eastEntries X s (b+1) = eastEntries X s (i+1) :=
      entries_flat (by omega) (fun j hj _ hjc => hjc.1 (hs.2 j (by omega)))
    have hz : pending s X (X+v.1) (b+1)=[] := by
      have hh := all_far_eastEntries_shift h.shift hm h.far (i+1-T)
      rw [show T+P+(i+1-T)=b+1 by omega,show T+(i+1-T)=i+1 by omega] at hh
      rw [pending,hx,hh,List.length_map,List.drop_length]
    have hl : l=[] := h₂.symm.trans hz
    exact ⟨i,hs,he,he.symm ▸ last_crossing_shift h.shift hi hs,by rw [h₁,hl],hz⟩
  · right
    have hf' : Flight s (X+v.1) b (r+P) := he.symm ▸ h.lift_flight hi hf
    have hr := hf.positive
    have hrt := east_return_shorter_than_period h.shift hm h.period
      (show T≤i+1 by omega) X hf.back (fun j h₀ => hf.abroad j (by omega))
    have hl : r<b := by
      have hn : r≠b := by
        intro hn
        have hx := crossing_source hb
        have hy := hf.back
        rw [hn] at hy
        omega
      omega
    refine ⟨i,r,hf,he,hl,hf',h₃,⟨?_,hf'.landing.2⟩,by omega,?_⟩
    · rw [Prod.ext_iff]
      have hy := congrArg Prod.snd (h.shift r (by omega)).1
      exact ⟨hf'.landing.1,hy⟩
    · rw [hf'.pending_fixed (by omega : X≤X+v.1),h₂,h₁]

/-- A call before the translated image of the present launch cannot
be terminal. Its recorded source returned before the present entry state. -/
theorem Panel.nested (h : Panel s T P v X) (ha : Crossing X s a)
    (hb : Crossing (X+v.1) s b) (he : b<a+P) :
    ∃ i r, Jump s X v P b i r ∧ r≤a := by
  rcases h.resolve hb with ⟨i,hi,hb',_⟩|⟨i,r,hj⟩
  · exact (ha.1 (hi.2 a (by omega))).elim
  · have := hj.launch
    exact ⟨i,r,hj,hj.source.before_next ha (by omega)⟩

#print axioms Flight.unique
#print axioms Panel.lift_flight
#print axioms Panel.resolve
#print axioms Panel.nested

end LangtonsAnt.FreshPieces.Fold
