import SignRigidClock
import SignRigidBits

/-!
# Turning the published first-visit classification into a guide

After two initial seed periods, only the 22 first-visit phases can
need the rule. Slots 0 through 9 of the shifted word correspond to
offsets −7 through +2 from the unproved turn. Each branch inspects
only a subset: a triple of turns or seven known marker turns.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

theorem accepted (hc : check=true) {r : Nat} (hr : r∈freshPhases) :
    Rule (fun i => certifiedColor (97+r+i)) := by
  have h : accepts r=true := List.all_eq_true.mp hc r hr
  unfold accepts at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    exact Or.inr (Or.inr ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,
      h.1.1.2,h.1.2,h.2⟩)
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with ⟨he,hx|hx⟩
    · exact Or.inl ⟨hx,he⟩
    · exact Or.inr (Or.inl ⟨he,hx⟩)

theorem period_seed : Repeats highwaySeed.toState 0 104 :=
  (at_start.mp (strips.mp (physical highwaySeed_highway) 5) · 4 · (by omega))

theorem guide_if (hc : check=true) : Guide highwaySeed.toState 208 := by
  intro n hn hf
  have hr := Nat.mod_lt n (by omega : 0<104)
  have he : 104*(n/104)+n%104=n := by omega
  have hk : 2≤n/104 := by omega
  have hp := (seed_firstVisit_iff hk hr).mp (by rwa [he])
  refine ⟨n-7,by omega,?_⟩
  have hh : (fun i => readColor highwaySeed.toState (n-7+i))=
      (fun i => certifiedColor (97+n%104+i)) := by
    funext i
    rw [highwaySeed_exact_reads]
    have hd : (n-7+i)%104=(97+n%104+i)%104 := by omega
    rw [certifiedColor,certifiedColor,hd]
  rw [hh]
  exact accepted hc hp

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
