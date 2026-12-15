import BlankHighway

/-!
# An exact one-sided splice into the standard highway

Phase 80 is heading south at (0,−2); no later query lies above
that row. Translating this landing to (3,Y) allows arbitrary prior
history above Y. The pose at 79 matches a westward predecessor,
but a southward pose at 78 makes every possible earlier positive
period incompatible with the standard future.
-/
namespace LangtonsAnt.Shuttle

def anchor := highwaySeed.toState

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem phases :
    (run anchor 78).dir=.north ∧
    (run anchor 79).pos=(0,-1) ∧ (run anchor 79).dir=.west ∧
    (run anchor 80).pos=(0,-2) ∧ (run anchor 80).dir=.south ∧
    ∀ k : Fin 104, (run anchor (80+k.val)).pos.2 ≤ -2 := by decide +kernel

theorem lower_future (k : Nat) : (run anchor (80+k)).pos.2 ≤ -2 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 104
    · exact phases.2.2.2.2.2 ⟨k,h⟩
    · have hp : (run anchor (80+(k-104)+104)).pos =
          ((run anchor (80+(k-104))).pos.1 + -2,(run anchor (80+(k-104))).pos.2 + -2) :=
        (highwaySeed_highway (80+(k-104)) (Nat.zero_le _)).1
      have he := congrArg Prod.snd hp
      rw [show 80+(k-104)+104=80+k by omega] at he
      have hi := ih (k-104) (by omega)
      simp only at he
      omega

def offset (Y : Int) : Point := (3,Y+2)

def gate (Y : Int) := translate (offset Y) (run anchor 80)

theorem gate_pose (Y : Int) : (gate Y).pos=(3,Y) ∧ (gate Y).dir=.south := by
  simp only [gate,translate,phases.2.2.2.1,phases.2.2.2.2.1]
  refine ⟨?_,True.intro⟩
  apply Prod.ext <;> simp only [offset,addPoint] <;> omega

theorem gate_low (Y : Int) (n : Nat) : (run (gate Y) n).pos.2 ≤ Y := by
  rw [gate,translate_run,← run_add]
  change Y+2+(run anchor (80+n)).pos.2 ≤ Y
  have := lower_future n
  omega

def Arrived (Y : Int) (s : State) :=
  s.pos=(3,Y) ∧ s.dir=.south ∧ ∀ p : Point, p.2 ≤ Y → s.board p=(gate Y).board p

theorem follows {Y : Int} {s : State} (h : Arrived Y s) (k : Nat) :
    (run s k).pos=(run (gate Y) k).pos ∧
    (run s k).dir=(run (gate Y) k).dir ∧
    ∀ p : Point, p.2 ≤ Y → (run s k).board p=(run (gate Y) k).board p := by
  induction k with
  | zero => exact ⟨h.1.trans (gate_pose Y).1.symm,h.2.1.trans (gate_pose Y).2.symm,h.2.2⟩
  | succ k ih =>
    obtain ⟨hp,hd,hb⟩ := ih
    have hc := hb _ (gate_low Y k)
    simp only [run_succ,step,hp,hd,hc,true_and]
    intro p hy
    simp [flip,hb p hy]

/-- At K the actual heading is south, unlike phase 78. At K+1
the westward predecessor already agrees; at K+2 all future colors
are fixed by the lower half-plane. -/
structure Entry (s : State) (K : Nat) (Y : Int) : Prop where
  mismatch : (run s K).dir=.south
  pos : (run s (K+1)).pos=(3,Y+1)
  dir : (run s (K+1)).dir=.west
  arrive : Arrived Y (run s (K+2))

variable {s : State} {K : Nat} {Y : Int}

theorem Entry.align (h : Entry s K Y) (j : Nat) :
    (run s (K+1+j)).pos = addPoint (offset Y) (run anchor (79+j)).pos ∧
    (run s (K+1+j)).dir = (run anchor (79+j)).dir := by
  cases j with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,h.pos,h.dir,phases.2.1,phases.2.2.1]
    refine ⟨?_,rfl⟩
    apply Prod.ext <;> simp only [offset,addPoint] <;> omega
  | succ j =>
    have hh := follows h.arrive j
    rw [gate,translate_run,← run_add anchor 80 j] at hh
    rw [show K+1+(j+1)=K+2+j by omega,show 79+(j+1)=80+j by omega,run_add]
    exact ⟨hh.1,hh.2.1⟩

theorem Entry.physical (h : Entry s K Y) : HighwayFrom s (K+1) 104 (-2,-2) := by
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb : HighwayFrom anchor 0 104 (-2,-2) := highwaySeed_highway
  obtain ⟨hp,hd⟩ := hb (79+j) (Nat.zero_le _)
  rw [Nat.add_assoc (K+1) j 104,(h.align (j+104)).1,(h.align (j+104)).2,
    (h.align j).1,(h.align j).2,← Nat.add_assoc 79 j 104,hp,hd]
  simp [addPoint,Int.add_assoc]

theorem repeat_dir {a : State} {T P : Nat} {v : Point} (h : HighwayFrom a T P v)
    (m : Nat) (hm : T ≤ m) (q : Nat) :
    (run a (m+q*P)).dir=(run a m).dir := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,(h (m+q*P) (by omega)).2,ih]

theorem Entry.earliest (h : Entry s K Y) {T Q : Nat} {v : Point}
    (hq : 0<Q) (hp : HighwayFrom s T Q v) : K+1 ≤ T := by
  apply Nat.le_of_not_gt
  intro ht
  have hc := repeat_dir hp K (by omega) 104
  have ha := (h.align (104*Q-1)).2
  rw [show K+1+(104*Q-1)=K+104*Q by omega,
      show 79+(104*Q-1)=78+Q*104 by rw [Nat.mul_comm Q 104];omega] at ha
  have hb : HighwayFrom anchor 0 104 (-2,-2) := highwaySeed_highway
  rw [hc,h.mismatch,repeat_dir hb 78 (by decide) Q,phases.1] at ha
  contradiction

end LangtonsAnt.Shuttle
