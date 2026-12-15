import ShuttleTrim

/-!
# Five initial columns suffice for every exact physical delay

The entire prefix up through the first positive translation period
retains five columns for the head and for the whole black support.
Here and below a width bound counts allowed column coordinates.
-/
namespace LangtonsAnt.Shuttle

def thin (n : Nat) : FiniteState := ⟨thinMarks n,(2,0),.north⟩

theorem thin_open (n : Nat) (p : Point) (hk : Keep (floorY n) p) :
    (thin n).toState.board p=(finish n).board p := by
  change decide (p ∈ thinMarks n)=(finish n).board p
  have he : p ∈ thinMarks n ↔ (finish n).board p=true := by
    rw [thin_mem,marks_iff]
    exact ⟨And.left,fun h => ⟨h,hk⟩⟩
  cases h : (finish n).board p
  · exact decide_eq_false (fun hm => by have hh := he.mp hm;rw [h] at hh;contradiction)
  · exact decide_eq_true (he.mpr h)

theorem thin_coupling (n j : Nat) :
    (run (thin n).toState j).pos=(run (finish n) j).pos ∧
    (run (thin n).toState j).dir=(run (finish n) j).dir ∧
    ∀ p, Keep (floorY n) p →
      (run (thin n).toState j).board p=(run (finish n) j).board p := by
  induction j with
  | zero => exact ⟨rfl,rfl,thin_open n⟩
  | succ j ih =>
    obtain ⟨hp,hd,hb⟩ := ih
    have hc := hb _ (keep_all n j)
    simp only [run_succ,step,hp,hd,hc,true_and]
    intro p hk
    simp [flip,hb p hk]

theorem thin_read (n j : Nat) :
    readColor (thin n).toState j=readColor (finish n) j := by
  obtain ⟨hp,_,hb⟩ := thin_coupling n j
  unfold readColor
  rw [hp]
  exact hb _ (keep_all n j)

theorem thin_balance (n j : Nat) :
    balance false (thin n).toState j=balance false (finish n) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he := thin_read n j
    unfold readColor at he
    simp only [balance,ih,he]

theorem thin_pose (n T P : Nat) (v : Point) :
    HighwayFrom (thin n).toState T P v ↔ HighwayFrom (finish n) T P v := by
  have hp := fun j => (thin_coupling n j).1
  have hd := fun j => (thin_coupling n j).2.1
  simp only [HighwayFrom,hp,hd]

theorem thin_standard (n T : Nat) (v : Point) :
    StandardHighwayFrom (thin n).toState T v ↔ StandardHighwayFrom (finish n) T v := by
  simp only [StandardHighwayFrom,thin_pose,thin_read]

theorem thin_pair (n : Nat) :
    Paired (thin n).toState (physicalStart n) (standardStart n) := by
  simp only [Paired,thin_pose,thin_standard]
  exact ⟨(first_physical n).1,(first_physical n).2,first_standard n⟩

theorem thin_ink (n j : Nat) (hj : j≤physicalStart n) (p : Point)
    (hp : (run (thin n).toState j).board p=true) : inFive n p := by
  induction j with
  | zero =>
    exact thin_bound n p (of_decide_eq_true hp)
  | succ j ih =>
    by_cases he : p=(run (thin n).toState j).pos
    · rw [he,(thin_coupling n j).1]
      have hh := (control n j (by omega)).1
      unfold withinHead at hh
      unfold inFive
      omega
    · apply ih (by omega)
      change flip (run (thin n).toState j).board (run (thin n).toState j).pos p=true at hp
      rwa [flip_other _ he] at hp

def Tight (n : Nat) (s : State) : Prop :=
  withinHead n s.pos ∧
  ∃ l : List Point, l.Nodup ∧ 10*n+32≤l.length ∧ l.length≤10*n+42 ∧
    (∀ p, p ∈ l ↔ s.board p=true) ∧ (∀ p ∈ l, inFive n p)

theorem thin_control (n j : Nat) (hj : j≤physicalStart n) :
    Tight n (run (thin n).toState j) := by
  obtain ⟨hn,he⟩ := marked_balance (thin n) (thin_nodup n) j
  rw [thin_balance,show (thin n).black=thinMarks n from rfl,thin_length] at he
  have hm : ∀ p : Point, p ∈ ((thin n).run j).black ↔
      (run (thin n).toState j).board p=true := by
    intro p
    rw [← FiniteState.toState_run]
    exact decide_eq_true_iff.symm
  obtain ⟨hh,hl,hu⟩ := control n j hj
  refine ⟨?_,((thin n).run j).black,hn,by omega,by omega,hm,?_⟩
  · rwa [(thin_coupling n j).1]
  · intro p hp
    exact thin_ink n j hj p ((hm p).mp hp)

theorem thin_delay (n d N : Nat) (he : d+N=physicalStart n) :
    Paired ((thin n).run d).toState N (N+25) ∧
    ∀ k, k≤N → Tight n (run ((thin n).run d).toState k) := by
  rw [FiniteState.toState_run]
  obtain ⟨hp,ha,hs,hc⟩ := thin_pair n
  have hu := (clocks n).2.2
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [shift_pose,he]
    exact hp
  · intro t p hq v hw
    have ht := ha (d+t) p hq v ((shift_pose _ _ _ _ _).mp hw)
    omega
  · rw [shift_canonical,← Nat.add_assoc,he,← hu]
    exact hs
  · intro t v hw
    have ht := hc (d+t) v ((shift_canonical _ _ _ _).mp hw)
    omega
  · intro k hk
    rw [← run_add]
    exact thin_control n (d+k) (by omega)

/-- Every delay is realized in five columns, including all black cells
and the entire trace from its start until the first physical onset. -/
theorem every_delay_five (N : Nat) :
    ∃ n d, 8*n*n+44*n≤N+10 ∧ d+N=physicalStart n ∧
      (4*n+11)*(4*n+11)≤2*N+141 ∧
      ((thin n).run d).black.Nodup ∧
      FiniteSupport ((thin n).run d).toState.board ∧
      Paired ((thin n).run d).toState N (N+25) ∧
      ∀ k, k≤N → Tight n (run ((thin n).run d).toState k) := by
  obtain ⟨n,hb,ht⟩ := choose_index N
  let d := physicalStart n-N
  have he : d+N=physicalStart n := by unfold d;omega
  exact ⟨n,d,hb,he,diameter_cost hb,(marked_balance (thin n) (thin_nodup n) d).1,
    ((thin n).run d).finiteSupport,thin_delay n d N he⟩

end LangtonsAnt.Shuttle
