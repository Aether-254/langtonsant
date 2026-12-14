import TrafficDepth

/-!
# Exact FIFO at two cuts separated by one drift

A launch index names the step entering the right half-plane, so the
arrival state is one step later. The queue stores launch indices at
the left cut, discarding one at each right-cut entry. The hypotheses
concern only poses and a finite clear prefix; no board agreement is
assumed.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

structure Panel (s : State) (T P : Nat) (v : Point) (X : Int) : Prop where
  shift : HighwayFrom s T P v
  advance : 0 < v.1
  period : 0 < P
  far : Beyond s T P X

def pending (s : State) (X R : Int) (t : Nat) : List Nat :=
  (eastEntries X s t).drop (eastEntries R s t).length

variable {s : State} {T P i a b e n t : Nat} {v : Point} {X R : Int}

theorem entries_succ (s : State) (X : Int) (t : Nat) :
    eastEntries X s (t+1) = eastEntries X s t ++
      (if (run s t).pos.1 < X ∧ X ≤ (run s (t+1)).pos.1 then [t] else []) := by
  simp only [eastEntries,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil,
    decide_eq_true_eq]

theorem entries_enter (hc : Crossing X s e) :
    eastEntries X s (e+1) = eastEntries X s e ++ [e] := by
  rw [entries_succ,ite_eq_left ⟨Int.lt_of_not_ge hc.1,hc.2⟩]

theorem entries_skip (hc : ¬ Crossing X s e) :
    eastEntries X s (e+1) = eastEntries X s e := by
  rw [entries_succ,ite_eq_right (fun h => hc ⟨Int.not_le_of_gt h.1,h.2⟩),List.append_nil]

theorem entries_tail (hn : i≤n) : ∃ l, eastEntries X s n=eastEntries X s i ++ l := by
  have h : List.range n = List.range i ++ (List.range (n-i)).map (i+·) := by
    rw [←List.range_add,show i+(n-i)=n by omega]
  unfold eastEntries
  rw [h,List.filter_append]
  exact ⟨_,rfl⟩

theorem entries_flat (hn : i≤n) (h : ∀ j, i≤j → j<n → ¬ Crossing X s j) :
    eastEntries X s n=eastEntries X s i := by
  induction n with
  | zero => rw [show i=0 by omega]
  | succ n ih =>
    by_cases he : i=n+1
    · rw [he]
    rw [entries_skip (h n (by omega) (by omega))]
    exact ih (by omega) (fun j h₀ h₁ => h j h₀ (by omega))

theorem crossing_source (hc : Crossing X s i) : (run s i).pos.1=X-1 := by
  have h₀ := hc.1
  have h₁ : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
  have h₂ := congrArg Prod.fst (crossing_pose hc).1
  rw [h₁,(crossing_pose hc).2] at h₂
  change (run s i).pos.1+1=X at h₂
  omega

theorem Panel.push (h : Panel s T P v X) (hc : Crossing X s i) :
    pending s X (X+v.1) (i+1)=pending s X (X+v.1) i ++ [i] := by
  have hle := east_count_antitone_by_drift h.shift h.advance h.far i
  have hx : (run s (i+1)).pos.1=X := congrArg Prod.fst (crossing_pose hc).1
  have hn : ¬ Crossing (X+v.1) s i := fun hr =>
    Int.not_le_of_gt (by have := h.advance;omega) hr.2
  unfold pending
  rw [entries_enter hc,entries_skip hn,List.drop_append_of_le_length hle]

theorem Panel.lift_launch (h : Panel s T P v X) (hc : Crossing X s i) :
    Crossing (X+v.1) s (i+P) := by
  have hi : T≤i := by
    by_cases he : i<T
    · exact (Int.not_le_of_gt (h.far _ (show i+1≤T+P by omega)) hc.2).elim
    omega
  have hx := congrArg Prod.fst (h.shift i hi).1
  have hy := congrArg Prod.fst (h.shift (i+1) (by omega)).1
  change (run s (i+P)).pos.1=(run s i).pos.1+v.1 at hx
  change (run s (i+1+P)).pos.1=(run s (i+1)).pos.1+v.1 at hy
  rw [show i+1+P=i+P+1 by omega] at hy
  unfold Crossing East at hc ⊢
  omega

theorem Panel.source (h : Panel s T P v X) (hc : Crossing (X+v.1) s b) :
    ∃ i, T≤i ∧ b=i+P ∧ Crossing X s i := by
  have hm := h.advance
  have hge : T+P≤b := by
    by_cases he : b<T+P
    · have := h.far _ (show b+1≤T+P by omega)
      have hx := hc.2
      unfold East at hx
      omega
    omega
  let i := b-P
  have hi : T≤i := by dsimp [i];omega
  have heq : b=i+P := by dsimp [i];omega
  refine ⟨i,hi,heq,?_⟩
  have hx := congrArg Prod.fst (h.shift i hi).1
  have hy := congrArg Prod.fst (h.shift (i+1) (by omega)).1
  change (run s (i+P)).pos.1=(run s i).pos.1+v.1 at hx
  change (run s (i+1+P)).pos.1=(run s (i+1)).pos.1+v.1 at hy
  rw [←heq] at hx
  rw [show i+1+P=b+1 by omega] at hy
  unfold Crossing East at hc ⊢
  omega

/-- The head of the queue is the unique matching crossing, including
its exact arrival point. The rest of the queue is left unchanged. -/
theorem Panel.pop (h : Panel s T P v X) (hc : Crossing (X+v.1) s b) :
    ∃ i l, T≤i ∧ b=i+P ∧ Crossing X s i ∧
      pending s X (X+v.1) b=i::l ∧ pending s X (X+v.1) (b+1)=l ∧
      (run s (b+1)).pos=addPoint (run s (i+1)).pos v := by
  obtain ⟨i,hi,he,hx⟩ := h.source hc
  have hp := h.period
  have hpre : eastEntries (X+v.1) s b=(eastEntries X s i).map (·+P) := by
    have hg := all_far_eastEntries_shift h.shift h.advance h.far (i-T)
    rwa [show T+P+(i-T)=b by omega,show T+(i-T)=i by omega] at hg
  obtain ⟨l,hl⟩ := entries_tail (X:=X) (s:=s) (show i+1≤b by omega)
  rw [entries_enter hx,List.append_assoc,List.singleton_append] at hl
  have hn : ¬ Crossing X s b := by
    intro he'
    have := crossing_source hc
    have := crossing_source he'
    have := h.advance
    omega
  refine ⟨i,l,hi,he,hx,?_,?_,?_⟩
  · unfold pending
    rw [hl,hpre,List.length_map,List.drop_left]
  · unfold pending
    rw [entries_enter hc,entries_skip hn,hpre,List.length_append,List.length_map,
      List.length_singleton,hl,←List.drop_drop,List.drop_left,List.drop_succ_cons,List.drop_zero]
  · rw [show b+1=i+1+P by omega]
    exact (h.shift (i+1) (by omega)).1

#print axioms Panel.push
#print axioms Panel.lift_launch
#print axioms Panel.pop

end LangtonsAnt.FreshPieces.Fold
