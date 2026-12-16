import ActiveMirror

/-!
# Fixed delay for the twenty-one history-independent phases

This uses precisely the existing certificates behind
fresh_phase_recovers_late, retaining their recovery times instead
of packaging the conclusions as unbounded eventual standardness.
No new trajectory computation is required.
-/
namespace LangtonsAnt.Bilateral.Active.Rescue
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock

variable {s r : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t f D H : Nat}

def Rapid (s : State) := ∃ t v, t≤33148 ∧ StandardHighwayFrom s t v

theorem plain {o : Point} (c : RecoveryCertificate f D o)
    (hf : f=104*H+i) (hd : D≤33148) (hs : AgreesBelow 0 s highwaySeed.toState)
    (k : Nat) :
    Rapid (flipCell (run s (104*(k+H)+i)) (run s (104*(k+H)+i)).pos) := by
  rw [show 104*(k+H)+i=104*k+f by omega]
  exact ⟨D,_,hd,c.after_blocks hs k⟩

theorem rotated {o : Point} (c : RotatedRecoveryCertificate f D d o)
    (hf : f=104*H+i) (hd : D≤33148) (hs : AgreesBelow 0 s highwaySeed.toState)
    (k : Nat) :
    Rapid (flipCell (run s (104*(k+H)+i)) (run s (104*(k+H)+i)).pos) := by
  rw [show 104*(k+H)+i=104*k+f by omega]
  exact ⟨D,_,hd,c.after_blocks hs k⟩

theorem quick {phi : Nat} (hphi : phi ∈ freshPhases) (h49 : phi ≠ 49)
    (hm : 18≤m) (hs : AgreesBelow 0 s highwaySeed.toState) :
    Rapid (flipCell (run s (104*m+phi)) (run s (104*m+phi)).pos) := by
  simp only [freshPhases, List.mem_cons, List.not_mem_nil, or_false] at hphi
  rcases hphi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨440, (-2, -2), by omega,
      highway_flip_recovers_at_phase_four hs m⟩
  · -- phase 5, history 12
    have e : m = (m - 12) + 12 := by omega
    rw [e]
    exact plain (H:=12) (i:=5) mature_phase_five_certificate (by omega) (by omega) hs (m - 12)
  · -- phase 6, history 18
    have e : m = (m - 18) + 18 := by omega
    rw [e]
    exact rotated (H:=18) (i:=6) (checkRotatedRecovery_sound phase_six_check) (by omega) (by omega) hs (m - 18)
  · -- phase 9, history 7
    have e : m = (m - 7) + 7 := by omega
    rw [e]
    exact rotated (H:=7) (i:=9) (checkRotatedRecovery_sound phase_nine_check) (by omega) (by omega) hs (m - 7)
  · -- phase 15, history 8
    have e : m = (m - 8) + 8 := by omega
    rw [e]
    exact rotated (H:=8) (i:=15) (checkRotatedRecovery_sound phase_fifteen_check) (by omega) (by omega) hs (m - 8)
  · -- phase 22, history 8
    have e : m = (m - 8) + 8 := by omega
    rw [e]
    exact rotated (H:=8) (i:=22) (checkRotatedRecovery_sound phase_twenty_two_check) (by omega) (by omega) hs (m - 8)
  · -- phase 23, history 3
    have e : m = (m - 3) + 3 := by omega
    rw [e]
    exact rotated (H:=3) (i:=23) (checkRotatedRecovery_sound phase_twenty_three_check) (by omega) (by omega) hs (m - 3)
  · -- phase 24, history 3
    have e : m = (m - 3) + 3 := by omega
    rw [e]
    exact rotated (H:=3) (i:=24) (checkRotatedRecovery_sound phase_twenty_four_check) (by omega) (by omega) hs (m - 3)
  · -- phase 32, history 13
    have e : m = (m - 13) + 13 := by omega
    rw [e]
    exact rotated (H:=13) (i:=32) (checkRotatedRecovery_sound phase_thirty_two_check) (by omega) (by omega) hs (m - 13)
  · -- phase 33, history 8
    have e : m = (m - 8) + 8 := by omega
    rw [e]
    exact rotated (H:=8) (i:=33) (checkRotatedRecovery_sound phase_thirty_three_check) (by omega) (by omega) hs (m - 8)
  · -- phase 34, history 1
    have e : m = (m - 1) + 1 := by omega
    rw [e]
    exact rotated (H:=1) (i:=34) (checkRotatedRecovery_sound phase_thirty_four_check) (by omega) (by omega) hs (m - 1)
  · -- phase 37, history 10
    have e : m = (m - 10) + 10 := by omega
    rw [e]
    exact plain (H:=10) (i:=37) phase_thirty_seven_certificate (by omega) (by omega) hs (m - 10)
  · -- phase 38, history 13
    have e : m = (m - 13) + 13 := by omega
    rw [e]
    exact plain (H:=13) (i:=38) phase_thirty_eight_certificate (by omega) (by omega) hs (m - 13)
  · -- phase 39, history 13
    have e : m = (m - 13) + 13 := by omega
    rw [e]
    exact rotated (H:=13) (i:=39) (checkRotatedRecovery_sound phase_thirty_nine_check) (by omega) (by omega) hs (m - 13)
  · -- phase 47, history 3
    have e : m = (m - 3) + 3 := by omega
    rw [e]
    exact plain (H:=3) (i:=47) phase_forty_seven_certificate (by omega) (by omega) hs (m - 3)
  · -- phase 48, history 9
    have e : m = (m - 9) + 9 := by omega
    rw [e]
    exact rotated (H:=9) (i:=48) (checkRotatedRecovery_sound phase_forty_eight_check) (by omega) (by omega) hs (m - 9)
  · exact absurd rfl h49
  · -- phase 52, history 5
    have e : m = (m - 5) + 5 := by omega
    rw [e]
    exact plain (H:=5) (i:=52) phase_fifty_two_certificate (by omega) (by omega) hs (m - 5)
  · -- phase 66, history 0
    have e : m = (m - 0) + 0 := by omega
    rw [e]
    exact plain (H:=0) (i:=66) phase_sixty_six_certificate (by omega) (by omega) hs (m - 0)
  · -- phase 94, history 0
    have e : m = (m - 0) + 0 := by omega
    rw [e]
    exact plain (H:=0) (i:=94) phase_ninety_four_certificate (by omega) (by omega) hs (m - 0)
  · -- phase 95, history 0
    have e : m = (m - 0) + 0 := by omega
    rw [e]
    exact plain (H:=0) (i:=95) phase_ninety_five_certificate (by omega) (by omega) hs (m - 0)
  · -- phase 96, history 6
    have e : m = (m - 6) + 6 := by omega
    rw [e]
    exact rotated (H:=6) (i:=96) (checkRotatedRecovery_sound phase_ninety_six_check) (by omega) (by omega) hs (m - 6)

end LangtonsAnt.Bilateral.Active.Rescue

/-!
# The actual phase-49 recovery tape in the old blank environment

Its middle 104-periodic fragment ends at the archived alignment,
not at some extrapolated later contact.
-/
namespace LangtonsAnt.Bilateral.Active.Rescue
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock

variable {s r : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t f D H : Nat}

def Segment (s : State) (u w : Nat) :=
  ∀ i, u≤i → i+104<w → readColor s (i+104)=readColor s i

def Pattern (s : State) :=
  Reads s 33148 104 ∨ ∃ R, 52421≤R ∧ Segment s 52421 R ∧ Reads s (R+8603) 104

theorem Rapid.pattern (h : Rapid s) : Pattern s := by
  obtain ⟨u,v,hu,hg⟩ := h
  exact Or.inl (fun i hi => hg.1.reads_periodic (by omega))

theorem Pattern.copy (h : Pattern s) (he : readColor r=readColor s) : Pattern r := by
  rcases h with hx|⟨R,hR,hm,ht⟩
  · exact Or.inl (fun i hi => by rw [he];exact hx i hi)
  · exact Or.inr ⟨R,hR,fun i hi hj => by rw [he];exact hm i hi hj,
      fun i hi => by rw [he];exact ht i hi⟩

theorem Pattern.pose (h : Pattern s) (d : Direction) (x : Point) :
    Pattern (LangtonsAnt.pose d x s) := by
  apply h.copy
  funext j
  rw [LangtonsAnt.pose,translate_readColor,rotate_readColor]

theorem reference (k j : Nat) (hj : j<align49 k) :
    readColor (flip49 blankEntryState k) j=readColor (Mirror.ref k) j := by
  have he (i : Nat) (hi : i<align49 k) : junkMask (run (Mirror.ref k) i).pos=false := by
    rw [Mirror.ref,(flip49_seed_ref_run k i).pos]
    exact ref49_avoids_junk k i hi
  rw [flip49_blank]
  change readColor (perturb junkMask (Mirror.ref k)) j=_
  rw [readColor,run_perturb_avoids _ _ j (fun i hi => he i (by omega))]
  change ((run (Mirror.ref k) j).board (run (Mirror.ref k) j).pos ^^
    junkMask (run (Mirror.ref k) j).pos)=_
  rw [he j hj,Bool.xor_false] <;> rfl

theorem phase49 (k : Nat) : Pattern (flip49 blankEntryState k) := by
  refine Or.inr ⟨align49 k,by unfold align49 trailDelay;omega,?_,?_⟩
  · intro j hj hj'
    rw [reference k _ hj',reference k j (by omega)]
    exact (Mirror.standard k).1.reads_periodic hj
  · have hh := y49_standard.of_regionAgree (flip49_blank_U k) y49_all_U
    exact fun j hj => hh.of_run.1.reads_periodic hj

end LangtonsAnt.Bilateral.Active.Rescue

/-!
# Pull the two recovery alternatives back to a literal singleton
-/
namespace LangtonsAnt.Bilateral.Active.Rescue
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock

variable {s r : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t f D H : Nat}

theorem pattern (hc : FirstContact (fun x => decide (x=q)) blank t) (hl : 13952≤t) :
    Pattern (run (singleBlack q) t) := by
  obtain ⟨m,i,hi,rfl⟩ : ∃ m i, i<104 ∧ t=12080+(104*m+i) :=
    ⟨(t-12080)/104,(t-12080)%104,by omega,by omega⟩
  have hm : 18≤m := by omega
  have hf : i ∈ freshPhases :=
    (seed_firstVisit_iff (k:=m) (by omega) hi).mp (blank_late_contact_firstVisit hc)
  have hr : Pattern (flipCell (run blankEntryState (104*m+i))
      (run blankEntryState (104*m+i)).pos) := by
    by_cases hh : i=49
    · rw [hh,show 104*m+49=phase49Time (m-13) by unfold phase49Time trailFlipTime;omega]
      exact phase49 _
    · exact (quick hf hh hm blank_entryAt).pattern
  have hp := hr.pose .north (-56,-30)
  rw [← flipCell_pose,← blank_run_entry] at hp
  have hq : (run blank (12080+(104*m+i))).pos=q := of_decide_eq_true hc.1
  have he : run (singleBlack q) (12080+(104*m+i)) =
      flipCell (run blank (12080+(104*m+i))) (run blank (12080+(104*m+i))).pos := by
    rw [singleBlack_eq_perturb,firstContact_state hc,flipCell_eq_perturb,hq]
  rwa [he]

end LangtonsAnt.Bilateral.Active.Rescue
