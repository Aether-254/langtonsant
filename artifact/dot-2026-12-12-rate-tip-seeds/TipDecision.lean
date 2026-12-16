import TipRealize

/-!
# A terminating global existence test and canonical witness synthesis
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

private def chooseKey {α : Type} (f : Nat → Option α) : Nat → Option α
  | 0 => none
  | n+1 => match f n with
    | some a => some a
    | none => chooseKey f n

private theorem chosen {α : Type} {f : Nat → Option α} {n : Nat} {a : α}
    (h : chooseKey f n=some a) : ∃ i<n, f i=some a := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [chooseKey] at h
    cases he : f n with
    | none =>
      rw [he] at h
      obtain ⟨i,hi,ha⟩ := ih h
      exact ⟨i,by omega,ha⟩
    | some b =>
      rw [he] at h
      exact ⟨n,by omega,he.trans h⟩

private theorem choice_iff {α : Type} {f : Nat → Option α} {n : Nat} :
    (chooseKey f n).isSome=true ↔ ∃ i<n, (f i).isSome=true := by
  induction n with
  | zero => simp [chooseKey]
  | succ n ih =>
    rw [chooseKey]
    cases he : f n with
    | none =>
      refine ⟨fun h => ?_,fun h => ?_⟩
      · obtain ⟨i,hi,ha⟩ := ih.mp h
        exact ⟨i,by omega,ha⟩
      obtain ⟨i,hi,ha⟩ := h
      have hn : i≠n := by intro e;rw [e,he] at ha;contradiction
      exact ih.mpr ⟨i,by omega,ha⟩
    | some a => exact ⟨fun _ => ⟨n,by omega,by rw [he];rfl⟩,fun _ => rfl⟩

def trial (v : View) (m : Nat) :=
  ((List.range (delay m-1)).all (fun j => !(marks v j))) &&
    anchor (marks v) (delay m-1) m

/-- Search over exactly the bounded index domain, with early success.
This does not perform the search for any concrete parameter. -/
def witness (m : Nat) : Option (Nat × Nat) :=
  chooseKey (fun i => chooseKey (fun w =>
    if trial (canonical m i w) m then some (i,w) else none) (2^area m)) ((m+1)/2)

def verdict (m : Nat) := (witness m).isSome

variable {m i w : Nat} {v : View}

theorem trial_iff (hm : 0<m) (hl : v.Legit) :
    trial v m=true ↔ Silent v (delay m-1) ∧ Train v (delay m-1) (delay m) := by
  rw [trial,Bool.and_eq_true,anchor_iff hm hl,List.all_eq_true]
  simp [Silent,marks,View.front]

theorem witness_sound (hm : 0<m) (h : witness m=some (i,w)) :
    i<(m+1)/2 ∧ w<2^area m ∧ (canonical m i w).Legit ∧
    Silent (canonical m i w) (delay m-1) ∧ Train (canonical m i w) (delay m-1) (delay m) := by
  obtain ⟨a,ha,h⟩ := chosen h
  obtain ⟨b,hb,h⟩ := chosen h
  split at h
  · next he =>
      cases h
      exact ⟨ha,hb,legit_seed _ _ _,(trial_iff hm (legit_seed _ _ _)).mp he⟩
  contradiction

theorem verdict_iff (hm : 0<m) : verdict m=true ↔ Occurs m := by
  constructor
  · intro h
    cases he : witness m with
    | none => rw [verdict,he] at h;contradiction
    | some z =>
      obtain ⟨i,w⟩ := z
      obtain ⟨_,_,hl,_,ht⟩ := witness_sound hm he
      exact ⟨_,_,hl,ht⟩
  intro h
  obtain ⟨i,hi,w,hw,hs,ht⟩ := h.normal hm
  have ht : trial (canonical m i w) m=true := (trial_iff hm (legit_seed _ _ _)).mpr ⟨hs,ht⟩
  exact choice_iff.mpr ⟨i,hi,choice_iff.mpr ⟨w,hw,by rw [ite_eq_left ht];rfl⟩⟩

theorem verdict_cycle (hm : 0<m) (hq : delay m<63) :
    verdict m=true ↔ ∃ (v : View) (t : Nat), v.Legit ∧
        Span.SignalCycle v.s v.a v.b v.c v.d t (delay m) := by
  rw [verdict_iff hm]
  constructor
  · rintro ⟨v,t,hl,h⟩
    have p : Phased v t (delay m) := ⟨0,by unfold delay;omega,by simp,h⟩
    exact ⟨v,t,hl,p.cycle⟩
  rintro ⟨v,t,hl,h⟩
  obtain ⟨d,_,_,p⟩ := phased_of_cycle hl (by unfold delay;omega) hq h
  exact ⟨v,t+d,hl,p⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.trial_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.witness_sound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.verdict_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.verdict_cycle
