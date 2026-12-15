import PulseClock

/-!
# Rigid trains of critical record gaps

Seven consecutive records spaced by 21 ticks force, after dropping at
most one initial gap and rotating, an east/south corner train. No
reflection is used: it would change the turn rule.
-/
namespace LangtonsAnt.FinitePassage.Pulse.View
open Span

variable {v : View} {t n : Nat}

/-- n consecutive gaps, each of exact length 21. -/
def Train (v : View) (t n : Nat) : Prop :=
  (∀ i≤n, v.front (t+21*i)) ∧
  (∀ i<n, ∀ j<20, ¬v.front (t+21*i+1+j))

theorem Train.first (p : v.Train t n) : v.front t := p.1 0 (Nat.zero_le _)

theorem Train.yaw (p : v.Train t n) : v.yaw.Train t n :=
  ⟨fun i hi => (v.yaw_front _).mpr (p.1 i hi),
    fun i hi j hj h => p.2 i hi j hj ((v.yaw_front _).mp h)⟩

theorem Train.short (p : v.Train t (n+1)) : v.Train t n :=
  ⟨fun i hi => p.1 i (by omega),fun i hi => p.2 i (by omega)⟩

theorem Train.tail (p : v.Train t (n+1)) : v.Train (t+21) n := by
  constructor
  · intro i hi
    rw [show t+21+21*i=t+21*(i+1) by omega]
    exact p.1 (i+1) (by omega)
  · intro i hi
    rw [show t+21+21*i=t+21*(i+1) by omega]
    exact p.2 (i+1) (by omega)

private theorem advance (h : v.front t)
    (h0 : (events v.s v.a v.b v.c v.d t 21).length=1)
    (h1 : (events v.s v.a v.b v.c v.d (t+1) 21).length=1) :
    v.front (t+21) ∧ ∀ j<20, ¬v.front (t+1+j) := by
  have he := event_change v.s v.a v.b v.c v.d t 21
  have hf := event_change v.s v.a v.b v.c v.d (t+1) 21
  have hg := event_change v.s v.a v.b v.c v.d (t+1) 20
  have hh := extent_step v.s v.a v.b v.c v.d t
  have hi := extent_step v.s v.a v.b v.c v.d (t+21)
  unfold front at h ⊢
  rw [ite_eq_left h] at hh
  rw [show t+1+20=t+21 by omega] at hg
  rw [show t+1+21=t+21+1 by omega] at hf
  have hx : events v.s v.a v.b v.c v.d (t+1) 20=[] := List.length_eq_zero_iff.mp (by omega)
  refine ⟨?_,fun j hj h' => Bool.false_ne_true ((empty_iff.mp hx j hj).symm.trans h')⟩
  split at hi <;> omega

theorem train_of_singletons (v : View) (T : Nat)
    (hs : ∀ i<127, (events v.s v.a v.b v.c v.d (T+i) 21).length=1) :
    ∃ u<21, v.Train (T+u) 6 := by
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp (hs 0 (by decide))
  rw [Nat.add_zero] at hu
  have hm : u∈events v.s v.a v.b v.c v.d T 21 := by rw [hu];simp
  obtain ⟨hi,hf⟩ := List.mem_filter.mp hm
  have hlt := List.mem_range.mp hi
  have step (i : Nat) (hi : i<6) (h : v.front (T+u+21*i)) :
      v.front (T+u+21*(i+1)) ∧ ∀ j<20, ¬v.front (T+u+21*i+1+j) := by
    rw [show T+u+21*(i+1)=T+u+21*i+21 by omega]
    apply advance h
    · rw [Nat.add_assoc];apply hs;omega
    · rw [Nat.add_assoc,Nat.add_assoc];apply hs;omega
  have all (i : Nat) (hi : i≤6) : v.front (T+u+21*i) := by
    induction i with
    | zero => exact hf
    | succ i ih => exact (step i (by omega) (ih (by omega))).1
  exact ⟨u,hlt,all,fun i hi => (step i hi (all i (by omega))).2⟩

private theorem orient (p : v.Train t n) (hl : v.Legit) (hw : v.wide t) :
    ∃ w : View, w.Train t n ∧ w.Legit ∧ w.wide t ∧ w.facing t=.east := by
  cases hd : v.facing t with
  | east => exact ⟨v,p,hl,hw,hd⟩
  | north =>
    exact ⟨v.yaw,p.yaw,v.yaw_legit hl,v.yaw_wide hw,by rw [yaw_facing,hd];rfl⟩
  | west =>
    exact ⟨v.yaw.yaw,p.yaw.yaw,v.yaw.yaw_legit (v.yaw_legit hl),
      v.yaw.yaw_wide (v.yaw_wide hw),by rw [yaw_facing,yaw_facing,hd];rfl⟩
  | south =>
    exact ⟨v.yaw.yaw.yaw,p.yaw.yaw.yaw,v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)),
      v.yaw.yaw.yaw_wide (v.yaw.yaw_wide (v.yaw_wide hw)),by rw [yaw_facing,yaw_facing,yaw_facing,hd];rfl⟩

theorem Train.corner (p : v.Train t 6) (hl : v.Legit) (hw : v.wide t) :
    ∃ (w : View) (u : Nat), w.Train u 5 ∧ w.Legit ∧ w.wide u ∧
      w.facing u=.east ∧ w.facing (u+21)=.south := by
  obtain ⟨w,hp,hq,hr,hd⟩ := orient p hl hw
  have h1 := w.horizontal_shift t
  rw [hd] at h1
  have aux (d : Direction) (h : d.horizontal=false) : d=.south ∨ d=.north := by
    cases d <;> simp [Direction.horizontal] at h ⊢
  rcases aux _ h1 with h2|h2
  · exact ⟨w,t,hp.short,hq,hr,hd,h2⟩
  have h3 := w.same_facing hr hp.first (hp.1 2 (by decide)) hd
  exact ⟨w.yaw,t+21,hp.tail.yaw,w.yaw_legit hq,w.yaw_wide (w.wide_mono hr (by omega)),
    by rw [yaw_facing,h2];rfl,by rw [yaw_facing,show t+21+21=t+42 by omega,h3];rfl⟩

end LangtonsAnt.FinitePassage.Pulse.View

#print axioms LangtonsAnt.FinitePassage.Pulse.View.train_of_singletons
#print axioms LangtonsAnt.FinitePassage.Pulse.View.Train.corner
