import MeterPair
import MeterFees

/-!
# Two allowed phases and indistinguishability through 95

For an eleven-site cap it is not necessary to accept matches to a
general cyclic phase. A shorter whitelist is exact. Two starts, each
with eleven black sites and the very same pose, show its worst-case
observation horizon cannot be reduced.
-/
namespace LangtonsAnt.Pigment.Meter
open Dial Fuse Seal
set_option maxHeartbeats 0
variable {i : Fin 104} {n : Nat} {f : FiniteState}

theorem eligible (cap : f.black.length≤11) (w : Window f.toState i n)
    (le : n≤116) (q : i.val=12 ∨ i.val=83) (bill : cost i n=11) :
    Signal f.toState i := by
  have min := (cardinal i).2.2.1.mpr q
  exact w.paid le (by omega) (by omega)

theorem allowed (cap : f.black.length≤11) :
    Immediate f.toState ↔ Window f.toState 12 80 ∨ Window f.toState 83 96 := by
  constructor
  · rintro ⟨j,h⟩
    rcases h.rigid cap with ⟨q,_⟩|⟨q,_⟩
    · rw [show j=12 from Fin.ext q] at h
      exact Or.inl (fun k _ => h k)
    rw [show j=83 from Fin.ext q] at h
    exact Or.inr (fun k _ => h k)
  rintro (a|b)
  · exact ⟨12,eligible cap a (by decide) (Or.inl rfl) known_fees.1⟩
  exact ⟨83,eligible cap b (by decide) (Or.inr rfl) known_fees.2.1⟩

theorem listed (cap : f.black.length≤11) (le : 96≤n) :
    Immediate f.toState ↔ Window f.toState 12 n ∨ Window f.toState 83 n := by
  constructor
  · rintro ⟨j,h⟩
    rcases h.rigid cap with ⟨q,_⟩|⟨q,_⟩
    · rw [show j=12 from Fin.ext q] at h
      exact Or.inl (fun k _ => h k)
    rw [show j=83 from Fin.ext q] at h
    exact Or.inr (fun k _ => h k)
  intro e
  exact (allowed cap).mpr (e.imp (fun a => a.shorten (by omega)) (fun a => a.shorten le))

private theorem short_pair (i : Fin 104) (anchor : i.val=83) (bill : cost i 95=10) :
    ∃ f g, Twins 95 11 f g := by
  have low : (mask i).length=11 := (cardinal i).2.2.1.mpr (Or.inr anchor)
  have fee10 : (fee i 95).length=10 := bill
  have blank : spare∉fee i 95 := fun x => spare_not i (sub_mask (by decide) x)
  let g := shape i (spare::fee i 95)
  have early : Window g.toState i 95 := by
    apply avoid (ps:=fee i 95) (incurs (by decide))
    intro k _ eq
    exact unused i (zone_iff.mpr ⟨k,eq⟩)
  have count : g.black.length=11 := by
    change (spare::fee i 95).length=11
    rw [List.length_cons,fee10]
  refine ⟨bare i,g,rewind_nodup _,List.nodup_cons.mpr ⟨blank,fee_nodup i 95⟩,low,count,
    rfl,rfl,?_,⟨i,bare_signal i⟩,?_⟩
  · exact fun k u => (bare_signal i k).trans (early k u).symm
  rintro ⟨j,h⟩
  rcases h.rigid (Nat.le_of_eq count) with ⟨a,_⟩|⟨a,_⟩
  · have e := (h 5).symm.trans (early 5 (by decide))
    rw [a,anchor] at e
    exact known_fees.2.2.2 e
  rw [show j=i from Fin.ext (a.trans anchor.symm)] at h
  have all := (match_list (i:=i) (ps:=spare::fee i 95)).mp h
  have sub : mask i ⊆ fee i 95 := by
    intro p m
    rcases List.mem_cons.mp (all.1 m) with rfl|u
    · exact (spare_not i m).elim
    exact u
  have nd : (mask i).Nodup := rewind_nodup _
  have lim := nd.length_le_of_subset sub
  omega

theorem eleven_twins : ∃ f g, Twins 95 11 f g :=
  short_pair 83 rfl known_fees.2.2.1

#print axioms eligible
#print axioms allowed
#print axioms listed
#print axioms eleven_twins
end LangtonsAnt.Pigment.Meter
