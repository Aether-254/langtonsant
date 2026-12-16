import CornerMachine

/-!
# Catalogue completeness for every physically possible assignment
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

variable {X Y : Int} {s : State} {b : Bool} {m d e j k n i : Nat}
    {a : Note} {claim : Claim}

private theorem chosen {c : Bool} {dir : Direction}
    (hc : (a.post.mask (!c)).testBit j=false)
    (hg : gate m b (n+1) j=true) (h : scan m b claim (n+1) j (code dir) k a=true) :
    let t := code (turn c dir)
    ∃ key, scan m b claim n (jump j t) t key (a.touch j c)=true := by
  rw [scan,fork,hg,Bool.not_true,Bool.false_or] at h
  dsimp only at h ⊢
  cases c
  · have ht := ((Bool.and_eq_true ..).mp h).1
    change a.post.o.testBit j=false at hc
    rw [hc,Bool.false_or] at ht
    have hr : code (turn false dir)=Nat.mod (Nat.add (code dir) 1) 4 := by cases dir <;> rfl
    rw [hr];exact ⟨_,ht⟩
  have ht := ((Bool.and_eq_true ..).mp h).2
  change a.post.z.testBit j=false at hc
  rw [hc,Bool.false_or] at ht
  have hl : code (turn true dir)=Nat.mod (Nat.add (code dir) 3) 4 := by cases dir <;> rfl
  rw [hl];exact ⟨_,ht⟩

theorem scan_sound (hm : m≤12) (hi : Interval m b s X Y)
    (hl : allowed m (!b) e)
    (he : (run s (delay m)).pos=launchPoint (!b) (nextX b X) (nextY b Y) e)
    (ht : i+n=delay m) (hp : (run s i).pos=point X Y j)
    (hf : Holds X Y s.board (run s i).board a)
    (h : scan m b claim n j (code (run s i).dir) k a=true) :
    ∃ key note, claim key e note=true ∧ Holds X Y s.board (run s (delay m)).board note := by
  induction n generalizing i j k a with
  | zero =>
    rw [Nat.add_zero] at ht
    subst i
    have hj : j=depart b e := point_inj (hp.symm.trans
      (he.trans (depart_point (Nat.le_trans hl.bound hm)).symm))
    rw [scan,terminal,hj,last_depart,legal_of_allowed hl,Nat.beq_refl] at h
    exact ⟨k,a,h,hf⟩
  | succ n ih =>
    have hg := hi.gate (by omega : i<delay m) hp
    rw [show delay m-i=n+1 by omega] at hg
    have hc : (run s i).board (point X Y j)=(run s i).board (run s i).pos := by rw [hp]
    obtain ⟨key,hk⟩ := chosen (hf.possible hc) hg h
    have hf' := hf.touch hc
    rw [←hp] at hf'
    refine ih (i:=i+1) (by omega) ?_ hf' hk
    change move (run s i).pos _=_
    rw [←jump_move hm hg,←hp]

/-- The adjacent launch is needed to certify the outgoing lag. A trajectory
starting with arbitrary older ink is covered, not just enumerated samples. -/
theorem inspect_sound (hm : m≤12) (hi : Interval m b s X Y)
    (hl : allowed m (!b) e)
    (he : (run s (delay m)).pos=launchPoint (!b) (nextX b X) (nextY b Y) e)
    (hd : allowed m b d) (hp : s.pos=launchPoint b X Y d)
    (h : inspect m b d claim=true) :
    ∃ key note, claim key e note=true ∧ Holds X Y s.board (run s (delay m)).board note := by
  have hs := hi.toStart
  unfold inspect at h
  rw [←hs.heading] at h
  rw [←launch_point (Nat.le_trans hd.bound hm)] at hp
  exact scan_sound (i:=0) hm hi hl he (Nat.zero_add _) hp hs.begin h

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.scan_sound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.inspect_sound
