import Landing2
import CanonicalClock

namespace LangtonsAnt.Oblique.Clock

theorem read_9976 : readColor blank 9976=true := by
  have h := packedTrace_sound before_checked 0 (by simp [before])
  change mark9976.toState.board mark9976.toState.pos=true at h
  rw [landed9976] at h
  exact h

theorem blank_formula (j : Nat) :
    readColor blank (9977+j)=standardColor (81+j) := by
  by_cases hj : j<2103
  · have hl : j+1<before.length := by
      rw [before,List.length_cons,List.length_map,List.length_range]
      exact Nat.succ_lt_succ hj
    have h := packedTrace_sound before_checked (j+1) hl
    have he : before[j+1]?.getD false=certifiedColor (81+j) := by
      rw [before,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_range hj]
      rfl
    rw [he,landed9976,←standardColor_eq_certifiedColor] at h
    unfold readColor at h ⊢
    rw [←run_add,show 9976+(j+1)=9977+j by omega] at h
    exact h
  · rw [show 9977+j=12080+(j-2103) by omega,blank_standard.2]
    unfold standardColor
    rw [show (j-2103)%104=(81+j)%104 by omega]

#print axioms read_9976
#print axioms blank_formula
end LangtonsAnt.Oblique.Clock

/-!
# Exact highway entrance on the blank board

"Physical" means position and incoming heading, with time 0 the
unmodified blank board and north-facing ant. The prescribed phase
of the literal 104-letter standard word has a later first start.
-/
namespace LangtonsAnt.Oblique.Clock

theorem first_clock : Fundamental blank 9977 104 (-2,-2) := by
  have hc : Reads blank 9977 104 := by
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.le.dest hi
    rw [Nat.add_assoc,blank_formula,blank_formula]
    unfold standardColor
    rw [show (81+(j+104))%104=(81+j)%104 by omega]
  obtain ⟨v,hv⟩ := hc.highway
  have he := unique hv blank_highway
  subst v
  refine ⟨by decide,hv,?_,?_⟩
  · intro T Q w hq g
    apply Nat.le_of_not_lt
    intro ht
    have hbad := (pull g hq blank_highway).reads_periodic (n:=9976) (by omega)
    rw [show 9976+104=9977+103 by decide,blank_formula,standardColor_eq_certifiedColor,
      read_9976] at hbad
    have hn : certifiedColor (81+103)≠true := by decide +kernel
    exact hn hbad
  · intro T Q w hq g
    apply Nat.le_of_not_lt
    intro hq'
    apply blank_minimal_read_period Q hq hq'
    intro j
    exact (pull blank_highway (by decide) g).reads_periodic (by omega)

variable {T Q : Nat} {w : Point}

theorem blank_physical : HighwayFrom blank T Q w ↔ (Q=0 ∧ w=(0,0)) ∨
    (9977≤T ∧ ∃ k : Nat, 0<k ∧ Q=104*k ∧ w=times (-2,-2) k) :=
  first_clock.translation_iff

theorem blank_positions : Spatial blank T Q w ↔ (Q=0 ∧ w=(0,0)) ∨
    (9976≤T ∧ ∃ k : Nat, 0<k ∧ Q=104*k ∧ w=times (-2,-2) k) :=
  first_clock.position_iff

theorem blank_headings : Heads blank T Q ↔ Q=0 ∨ 9977≤T ∧ 104∣Q :=
  first_clock.head_iff

theorem blank_reads : Reads blank T Q ↔ Q=0 ∨ 9977≤T ∧ 104∣Q :=
  first_clock.read_iff

theorem blank_phases {a b : Nat} : Synced blank a b ↔
    a=b ∨ (9977≤a ∧ 9977≤b ∧ a%104=b%104) :=
  first_clock.synced_iff

theorem first_standard : StandardHighwayFrom blank 10000 (-2,-2) := by
  refine ⟨fun i hi => first_clock.shift i (by omega),?_⟩
  intro j
  rw [show 10000+j=9977+(23+j) by omega,blank_formula]
  unfold standardColor
  rw [show (81+(23+j))%104=j%104 by omega]

theorem blank_standard_iff : StandardHighwayFrom blank T w ↔
    w=(-2,-2) ∧ ∃ k : Nat, T=10000+104*k := by
  have hs : Synced blank T 10000 ↔ ∃ k : Nat, T=10000+104*k := by
    rw [blank_phases]
    constructor
    · intro h
      exact ⟨(T-10000)/104,by omega⟩
    · rintro ⟨k,rfl⟩
      omega
  constructor
  · intro h
    exact ⟨unique h.1 blank_highway,hs.mp (fun j => (h.2 j).trans (first_standard.2 j).symm)⟩
  · rintro ⟨rfl,h⟩
    have ht : 10000≤T := by obtain ⟨k,hk⟩ := h;omega
    exact ⟨fun i hi => first_clock.shift i (by omega),
      fun j => (hs.mpr h j).trans (first_standard.2 j)⟩

#print axioms first_clock
#print axioms blank_physical
#print axioms blank_positions
#print axioms blank_headings
#print axioms blank_reads
#print axioms blank_phases
#print axioms first_standard
#print axioms blank_standard_iff
end LangtonsAnt.Oblique.Clock
