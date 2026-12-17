import SignQuotaTrim

/-!
# Persistent source quota characterizes an entire reset period

Cofinal bounded deficit already forces eventual exact block increments.
There is no hypothesis of stabilization of moving windows. The rate
comes from the persistent coincidence graph, not a finite-history test.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral Bilateral.Active

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem positive (s : State) (hp : 0<P) : 0<rate s P := by
  obtain ⟨T,W,hc⟩ := base s hp
  obtain ⟨i,_,_,_,hm,_⟩ := hc.anchor (Nat.le_refl _)
  rw [←rotate s P i]
  have hu := mono hp (Mark s P) i
  rw [tally,Nat.add_zero,tick_on hm] at hu
  unfold quota
  omega

def Whole (s : State) (P a : Nat) :=
  ∃ C, ∀ B, ∃ m, B≤m ∧ m*rate s P ≤ size s a (m*P) + C

theorem whole_iff (hp : 0<P) : Whole s P a ↔ AtQuota s P a := by
  constructor
  · rintro ⟨C,hc⟩
    refine ⟨C,?_⟩
    intro B
    obtain ⟨m,hm,hv⟩ := hc B
    have := Nat.le_mul_of_pos_right m hp
    exact ⟨m*P,by omega,by rwa [blocks]⟩
  intro h
  obtain ⟨T,ht⟩ := (metric_iff hp).mp h
  refine ⟨T-a,?_⟩
  intro B
  exact ⟨B,Nat.le_refl _,by rw [←blocks s P a B];exact trimmed ht hp _ _⟩

def Increments (s : State) (P a : Nat) :=
  ∃ B, ∀ n, B≤n → size s a (n+P) = size s a n + rate s P

theorem AtQuota.increments (h : AtQuota s P a) (hp : 0<P) : Increments s P a := by
  obtain ⟨B,hb⟩ := h.new hp
  obtain ⟨T,W,hc⟩ := base s hp
  refine ⟨B+T+W,?_⟩
  intro n hn
  have he : tally (First s a) (a+n) P = quota s P (a+n) P := by
    apply Nat.le_antisymm
    · exact compare (fun i hi _ hh => hc.marked (by omega) (by omega) hh)
    exact compare (fun i hi _ => hb i (by omega))
  rw [count,count,split,he,rotate]

theorem at_least (hp : 0<P)
    (h : ∀ n, B≤n → size s a n + rate s P ≤ size s a (n+P)) : AtQuota s P a := by
  have hh (m : Nat) :
      quota s P a (B+m*P) ≤ size s a (B+m*P) + B := by
    induction m with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact Nat.le_trans (cap _ _ _) (by omega)
    | succ m ih =>
      have := h (B+m*P) (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc,advance]
      omega
  exact ⟨B,fun m => ⟨B+m*P,by have := Nat.le_mul_of_pos_right m hp;omega,hh m⟩⟩

theorem increments_iff (hp : 0<P) : Increments s P a ↔ AtQuota s P a :=
  ⟨fun ⟨_,h⟩ => at_least hp (fun i hi => Nat.le_of_eq (h i hi).symm),
    fun h => h.increments hp⟩

theorem physical_iff (hs : Supply s) (hp : 0<P) :
    AtQuota s P a ↔ ∃ T v, HighwayFrom s T P v :=
  (metric_iff hp).trans (metric.symm.trans (criterion (Bridge.supply.mp hs)))

theorem whole_period (hs : Supply s) (hp : 0<P) :
    (∃ C, ∀ B, ∃ m, B≤m ∧ m*rate s P ≤ size s a (m*P)+C) ↔
      ∃ T v, HighwayFrom s T P v :=
  (whole_iff hp).trans (physical_iff hs hp)

theorem divergent (hs : Supply s) (hp : 0<P)
    (hn : ¬∃ T v, HighwayFrom s T P v) (a C : Nat) :
    ∃ B, ∀ n, B≤n → size s a n + C < quota s P a n := by
  apply Classical.byContradiction
  intro hh
  apply hn
  apply (physical_iff (a:=a) hs hp).mp
  refine ⟨C,?_⟩
  intro B
  apply Classical.byContradiction
  intro hx
  exact hh ⟨B,fun n h => Nat.lt_of_not_ge (fun he => hx ⟨n,h,he⟩)⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota
