import SignDormantExtract

/-!
# Two realized forks and one obstruction

The zero triple possible for abstract binary streams is impossible
for time-zero ant observation. No conclusion on attainment of the
positive cancellation branch is needed here.
-/

namespace LangtonsAnt.SignTrace.Dormant
open Signature (Profile Certified extract)
open Onset (Clocks)

variable {s : State} {u a L p : Nat} {v : Point}

theorem zero (hc : Clocks s s.board u a L p v) (hz : L=0) :
    u=9977 ∧ a=9977 ∧ p=104 ∧ v=rotatePoint s.dir (-2,-2) := by
  obtain ⟨hu,ha,_,hp,hv⟩ := Onset.determined hc (clocks ((Onset.absent hc).mp hz))
  exact ⟨hu,ha,hp,hv⟩

theorem restricted (hc : Clocks s s.board u a L p v) :
    (u=a ∧ L<u) ∨ (u=L ∧ a<u) ∨ (a=L ∧ u<a) := by
  rcases Onset.shape hc with ⟨hu,_,hz⟩|hh
  · have := (zero hc hz).1
    omega
  exact hh

theorem immediate (hc : Clocks s s.board 0 a L p v) : a=L ∧ 0<a := by
  have := restricted hc
  omega

theorem positive_contact {f : FiniteState} {P : Nat} {w : Point}
    (hp : 0<P) (h : HighwayFrom f.toState 0 P w) :
    ∃ r, extract f 0 P w=some r ∧ r.u=0 ∧ r.a=r.L ∧ 0<r.L := by
  have hr := Signature.certified h hp
  have hu := hr.clock.motion.entry _ _ _ hp h
  have hs := restricted hr.clock
  exact ⟨_,Signature.extract_iff.mpr ⟨hp,h,hr⟩,by omega,by omega,by omega⟩

theorem blank_witness :
    extract finiteBlank 9977 104 (-2,-2)=some (preset .north) ∧
      (preset .north).u=(preset .north).a ∧ (preset .north).L<(preset .north).u := by
  have hr : Certified finiteBlank (preset .north) := ⟨clocks (fun _ => rfl),step (fun _ => rfl)⟩
  exact ⟨Signature.extract_iff.mpr ⟨by decide,Oblique.Clock.first_clock.shift,hr⟩,rfl,by decide⟩

theorem seed_witness :
    ∃ r, extract highwaySeed 0 104 (-2,-2)=some r ∧ r.u=0 ∧ r.a=r.L ∧ 0<r.L :=
  positive_contact (by decide) highwaySeed_highway

end LangtonsAnt.SignTrace.Dormant
