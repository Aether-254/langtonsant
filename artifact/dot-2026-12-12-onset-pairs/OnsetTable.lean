import OnsetTheory

/-!
# The finite last-visit table of the southwest guide

The digit tables are data, not premises: the kernel compares all
104 entries with the release dynamics. A phase i can reappear only
as phase j of copies 0,1,2,3, since every further copy lies strictly
to the left of the entire first block. Every excluded phase comes
with an explicit forward return, avoiding any search for a witness.
-/
namespace LangtonsAnt.Onset

def delays : List Nat :=
  [2,7,23,24,25,26,27,28,29,30,33,
   34,35,36,37,44,55,96,97,101,102,103]

def rowX (i : Nat) : Nat :=
  (0x23322110011223322332233445566554455445544554455445544334433223322332211223344332233443322334433221122334
    >>> (4*i)) % 16

def rowY (i : Nat) : Nat :=
  (0x55665566556655443344556677665544332211223344554433221100112233221122332233443344334455665566556677667788
    >>> (4*i)) % 16

def returnTime (i : Nat) : Nat := i +
  ((0x50500004040808000c040408080c5c1c1c4c040408081400000000000000006c6c0000000000040408080c0c0010040408080c0c106c6c00040474502c2c04045c08040408505c04040c381c1c04043c080404082840404c44040444080404080000580404000000
    >>> (8*i)) % 256)

def Hit (i j m : Nat) : Prop :=
  i < j+m*104 ∧ rowX j=rowX i+2*m ∧ rowY j=rowY i+2*m

instance (i j m : Nat) : Decidable (Hit i j m) := by unfold Hit;infer_instance

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem phase_digits :
    ∀ i : Fin 104, (run guide i.val).pos=((rowX i.val:Int)-4,(rowY i.val:Int)-8) ∧
      rowX i.val≤6 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem digit_check :
    delays.Nodup ∧ delays.length=22 ∧
    (∀ g ∈ delays, ∀ j : Fin 104, ∀ m : Fin 4, ¬ Hit (103-g) j.val m.val) ∧
    (∀ i : Fin 104, 103-i.val ∈ delays ∨
      Hit i.val (returnTime i.val % 104) (returnTime i.val / 104)) := by decide +kernel

theorem coordinate {j : Nat} (hj : j<104) (m : Nat) :
    (run guide (j+m*104)).pos=
      ((rowX j:Int)-4-2*m,(rowY j:Int)-8-2*m) := by
  have he : (run guide j).pos=((rowX j:Int)-4,(rowY j:Int)-8) :=
    (phase_digits ⟨j,hj⟩).1
  rw [(copies guide_highway j (Nat.zero_le _) m).1,he,southwest_offset]
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem hit_iff {i j : Nat} (hi : i<104) (hj : j<104) (m : Nat) :
    Hit i j m ↔ i<j+m*104 ∧ (run guide (j+m*104)).pos=(run guide i).pos := by
  have he : (run guide i).pos=((rowX i:Int)-4,(rowY i:Int)-8) :=
    (phase_digits ⟨i,hi⟩).1
  rw [coordinate hj m,he]
  simp only [Hit,Prod.mk.injEq]
  omega

theorem last_iff {i : Nat} (hi : i<104) : Last guide i ↔ 103-i ∈ delays := by
  constructor
  · intro h
    rcases digit_check.2.2.2 ⟨i,hi⟩ with he | hh
    · exact he
    · have hs : Hit i (returnTime i % 104) (returnTime i / 104) := hh
      obtain ⟨hl,hk⟩ := (hit_iff hi (Nat.mod_lt _ (by decide)) _).mp hs
      exact (h _ hl hk).elim
  · intro he k hk hp
    let j := k%104
    let m := k/104
    have hj : j<104 := by unfold j;omega
    have hq : j+m*104=k := by unfold j m;omega
    have hh : Hit i j m := (hit_iff hi hj m).mpr (by rw [hq];exact ⟨hk,hp⟩)
    have hx : rowX j≤6 := (phase_digits ⟨j,hj⟩).2
    have hm : m<4 := by have := hh.2.1;omega
    have hn : ¬ Hit (103-(103-i)) j m := digit_check.2.2.1 _ he ⟨j,hj⟩ ⟨m,hm⟩
    rw [show 103-(103-i)=i by omega] at hn
    exact hn hh

theorem classification (T U : Nat) :
    Attained T U ↔ T≤U ∧ U<T+104 ∧ (T=0 ∨ U-T ∈ delays) := by
  rw [attainable_iff,Permitted]
  by_cases h : T≤U ∧ U<T+104
  · have he : T+103-U<104 := by omega
    rw [last_iff he,show 103-(T+103-U)=U-T by omega]
  · constructor <;> rintro ⟨ha,hb,_⟩ <;> exact (h ⟨ha,hb⟩).elim

end LangtonsAnt.Onset
