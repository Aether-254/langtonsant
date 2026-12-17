import SignRigidStep

/-!
# Propagation along a guide

Every first discrepancy must be at a cell not yet queried in the
aligned guide. Thus the short probe rule is needed only at those
first visits not covered by initialization.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

open Delta

def Guide (z : State) (N : Nat) :=
  ∀ n, N≤n → FirstVisitAt z n →
    ∃ a, n=a+7 ∧ Rule (fun i => readColor z (a+i))

variable {s z : State} {t i n N : Nat}

theorem Seeded.locations (h : Seeded s z t n) (hi : i≤n) :
    Same s (t+i) (t+n) ↔ Same z i n := by
  have he := observe h (show i+(n-i)≤n by omega)
  rwa [Hit,Hit,Nat.add_assoc,Nat.add_sub_cancel' hi] at he

theorem Seeded.revisit (h : Seeded s z t n) (hi : i<n) (hr : Same z i n) :
    readColor s (t+n)=readColor z n := by
  have hb : atSite s (t+i) (t+n)=atSite z i n := by
    rw [(flip_at ((h.locations (by omega)).mpr hr)).2,(flip_at hr).2,h _ hi]
  suffices aux : ∀ k, i≤k → k≤n → atSite s (t+k) (t+n)=atSite z k n from
    aux n (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro hl _
    rw [show 0=i by omega]
    exact hb
  | succ k ih =>
    intro hl hk
    by_cases he : i=k+1
    · rwa [←he]
    rw [←Nat.add_assoc]
    by_cases hv : Same z k n
    · rw [(flip_at hv).1,(flip_at ((h.locations (by omega)).mpr hv)).1,h _ (by omega)]
    have hw := mt (h.locations (show k≤n by omega)).mp hv
    rw [Classical.byContradiction (mt difference_iff.mp hw),
      Classical.byContradiction (mt difference_iff.mp hv)]
    exact ih (by omega) (by omega)

theorem necessary (h : Seeded s z t n) (he : readColor s (t+n)≠readColor z n) :
    FirstVisitAt z n := by
  intro i hi hr
  exact he (h.revisit hi hr.symm)

theorem propagate (hg : Guide z N) (hp : Probes s z t)
    (hs : Seeded s z t N) (n : Nat) :
    readColor s (t+n)=readColor z n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<N
    · exact hs n hn
    apply Classical.byContradiction
    intro he
    obtain ⟨a,rfl,hr⟩ := hg n (by omega) (necessary ih he)
    exact he (rule_step hp ih hr)

theorem from_strip (h : Strip s z t 0 5) : Probes s z t := by
  intro a
  have hp := window.mp h a
  rw [Nat.zero_add] at hp
  exact hp 4 (by omega)

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
