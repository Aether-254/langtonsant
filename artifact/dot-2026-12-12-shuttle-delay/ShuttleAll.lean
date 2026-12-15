import ShuttleRoll
import ShuttleExact

/-!
# Reading the shuttle balance on the exact list of black cells

Here the ant and its support are the ordinary release FiniteState.
The identity in this file does not use the particular shuttle before
its final specialization.
-/
namespace LangtonsAnt.Shuttle

theorem toggle_length (l : List Point) (p : Point) (hl : l.Nodup) :
    (toggleCells l p).Nodup ∧
    ((toggleCells l p).length:Int) = (l.length:Int)+bill (decide (p ∈ l)) := by
  by_cases h : p ∈ l
  · rw [toggleCells,ite_eq_left h,decide_eq_true h]
    refine ⟨hl.sublist List.filter_sublist,?_⟩
    rw [← hl.erase_eq_filter,List.length_erase_of_mem h]
    have hn : 0<l.length := List.length_pos_of_mem h
    change ((l.length-1:Nat):Int)=(l.length:Int)+ -1
    omega
  · rw [toggleCells,ite_eq_right h,decide_eq_false h]
    exact ⟨List.nodup_cons.mpr ⟨h,hl⟩,by simp [bill]⟩

theorem marked_balance (s : FiniteState) (h : s.black.Nodup) (k : Nat) :
    (s.run k).black.Nodup ∧
    ((s.run k).black.length:Int)=(s.black.length:Int)+balance false s.toState k := by
  induction k with
  | zero => exact ⟨h,by simp [FiniteState.run,balance]⟩
  | succ k ih =>
    obtain ⟨hn,hl⟩ := toggle_length (s.run k).black (s.run k).pos ih.1
    refine ⟨hn,?_⟩
    change ((toggleCells (s.run k).black (s.run k).pos).length:Int)=_
    rw [hl,ih.2,balance,← FiniteState.toState_run,Int.add_assoc]
    simp [FiniteState.toState]

def finiteStart (n : Nat) : FiniteState := ⟨marks n,(2,0),.north⟩

theorem finite_start (n : Nat) : (finiteStart n).toState=finish n := by
  have hb : (fun p => decide (p ∈ marks n))=(finish n).board := by
    funext p
    by_cases h : p ∈ marks n
    · rw [decide_eq_true h,(marks_iff n p).mp h]
    · have hh := mt (marks_iff n p).mpr h
      rw [decide_eq_false h,Bool.eq_false_iff.mpr hh]
  change State.mk (fun p => decide (p ∈ marks n)) (2,0) .north = _
  rw [hb]
  rfl

def snapshot (n k : Nat) := (finiteStart n).run k

theorem snapshot_state (n k : Nat) : (snapshot n k).toState = run (finish n) k := by
  rw [snapshot,FiniteState.toState_run,finite_start]

theorem snapshot_black (n k : Nat) (p : Point) :
    p ∈ (snapshot n k).black ↔ (run (finish n) k).board p=true := by
  rw [← snapshot_state]
  exact (decide_eq_true_iff).symm

theorem snapshot_length (n k : Nat) :
    (snapshot n k).black.Nodup ∧
    ((snapshot n k).black.length:Int)=10*(n:Int)+49+balance false (finish n) k := by
  obtain ⟨hn,hl⟩ := marked_balance (finiteStart n) (marks_nodup n) k
  rw [finite_start,show (finiteStart n).black=marks n from rfl,marks_length] at hl
  exact ⟨hn,by simpa [snapshot] using hl⟩

end LangtonsAnt.Shuttle

/-!
# Uniform control all the way to the first translating pose

Both the position and the exact count are bounded **after every
individual update**, not merely at the returns to the center.
-/
namespace LangtonsAnt.Shuttle

def withinHead (n : Nat) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 4 ∧ -(2*(n:Int)+4) ≤ p.2 ∧ p.2 ≤ 2*(n:Int)+4

def withinInk (n : Nat) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 7 ∧ -(2*(n:Int)+11) ≤ p.2 ∧ p.2 ≤ 2*(n:Int)+4

theorem final_bill (n : Nat) :
    balance false (finish n) (physicalStart n) = -1 := by
  obtain ⟨s,a,hw,h⟩ := exitArc (opening n)
  have hb := h.above 0 (4:Port)
  rw [Int.ofNat_zero,Int.add_zero] at hb
  change s.board (cell true (stopRow n) 4) = false at hb
  have hp : s.pos=cell true (stopRow n) 4 := h.pos
  rw [show physicalStart n=splitTime n+1 by unfold physicalStart splitTime epoch;omega,
    balance,hw.walk.1,hw.net,hp,hb]
  rfl

theorem control (n j : Nat) (hj : j≤physicalStart n) :
    withinHead n (run (finish n) j).pos ∧
    -6 ≤ balance false (finish n) j ∧ balance false (finish n) j ≤ 4 := by
  have ht : physicalStart n=splitTime n+1 := by unfold physicalStart splitTime epoch;omega
  by_cases h : j≤splitTime n
  · obtain ⟨s,a,hw,_⟩ := exitArc (opening n)
    obtain ⟨hx,hx'⟩ := hw.walk.2 j h
    obtain ⟨hy,hy',hl,hh⟩ := hw.bound j h
    exact ⟨⟨hx,hx',hy,hy'⟩,hl,hh⟩
  · rw [show j=physicalStart n by omega,final_bill,ht,(enters n).pos]
    unfold withinHead
    rw [floor_eq]
    simp only
    omega

theorem ink_control (n j : Nat) (hj : j≤physicalStart n) (p : Point)
    (hp : (run (finish n) j).board p=true) : withinInk n p := by
  induction j with
  | zero => exact (exact_rectangle n).1 p ((marks_iff n p).mpr hp)
  | succ j ih =>
    by_cases he : p=(run (finish n) j).pos
    · rw [he]
      have hh := (control n j (by omega)).1
      unfold withinHead at hh
      unfold withinInk
      omega
    · apply ih (by omega)
      change flip (run (finish n) j).board (run (finish n) j).pos p=true at hp
      rwa [flip_other _ he] at hp

def Corridor (n : Nat) (s : State) : Prop :=
  withinHead n s.pos ∧
  ∃ l : List Point, l.Nodup ∧ 10*n+43≤l.length ∧ l.length≤10*n+53 ∧
    (∀ p, p ∈ l ↔ s.board p=true) ∧ (∀ p ∈ l, withinInk n p)

theorem corridor (n j : Nat) (hj : j≤physicalStart n) :
    Corridor n (run (finish n) j) := by
  obtain ⟨hh,hl,hu⟩ := control n j hj
  obtain ⟨hd,he⟩ := snapshot_length n j
  refine ⟨hh,(snapshot n j).black,hd,by omega,by omega,snapshot_black n j,?_⟩
  intro p hp
  exact ink_control n j hj p ((snapshot_black n j p).mp hp)

theorem final_mass (n : Nat) :
    (snapshot n (physicalStart n)).black.length=10*n+48 := by
  have hh := (snapshot_length n (physicalStart n)).2
  rw [final_bill] at hh
  omega

end LangtonsAnt.Shuttle

/-!
# Every prescribed physical onset, with square-root-size starts

The integer parameter n satisfies 8n²+44n ≤ N+10. The whole
N-step prefix until the first translating pose stays in the same
five-column corridor and in the same ten-unit mass band.
-/
namespace LangtonsAnt.Shuttle

theorem shift_pose (s : State) (d T P : Nat) (v : Point) :
    HighwayFrom (run s d) T P v ↔ HighwayFrom s (d+T) P v := by
  constructor
  · intro h j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show d≤j by omega)
    simpa only [← run_add,← Nat.add_assoc] using h k (by omega)
  · intro h j hj
    simpa only [← run_add,← Nat.add_assoc] using h (d+j) (by omega)

theorem shift_canonical (s : State) (d T : Nat) (v : Point) :
    StandardHighwayFrom (run s d) T v ↔ StandardHighwayFrom s (d+T) v := by
  unfold StandardHighwayFrom
  rw [shift_pose]
  simp only [readColor,← run_add,← Nat.add_assoc]

def Paired (s : State) (T U : Nat) : Prop :=
  HighwayFrom s T 104 (-2,-2) ∧
  (∀ t p, 0<p → ∀ v, HighwayFrom s t p v → T ≤ t) ∧
  StandardHighwayFrom s U (-2,-2) ∧
  (∀ t v, StandardHighwayFrom s t v → U ≤ t)

theorem at_delay (n N d : Nat) (h : d+N=physicalStart n) :
    Paired (run (finish n) d) N (N+25) ∧
    ∀ k, k≤N → Corridor n (run (run (finish n) d) k) := by
  obtain ⟨hp,he⟩ := first_physical n
  obtain ⟨hs,hc⟩ := first_standard n
  have hu := (clocks n).2.2
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [shift_pose,h]
    exact hp
  · intro t p hq v hw
    have ht := he (d+t) p hq v ((shift_pose _ _ _ _ _).mp hw)
    omega
  · rw [shift_canonical,← Nat.add_assoc,h,← hu]
    exact hs
  · intro t v hw
    have ht := hc (d+t) v ((shift_canonical _ _ _ _).mp hw)
    omega
  · intro k hk
    rw [← run_add]
    exact corridor n (d+k) (by omega)

theorem choose_index (N : Nat) :
    ∃ n, 8*n*n+44*n≤N+10 ∧ N≤physicalStart n := by
  induction N with
  | zero => exact ⟨0,by decide⟩
  | succ N ih =>
    obtain ⟨n,hb,ht⟩ := ih
    by_cases h : N+1≤physicalStart n
    · exact ⟨n,by omega,h⟩
    · refine ⟨n+1,?_⟩
      simp only [physicalStart,Nat.mul_add,Nat.add_mul,Nat.mul_one] at h ht ⊢
      omega

theorem diameter_cost {n N : Nat} (h : 8*n*n+44*n≤N+10) :
    (4*n+11)*(4*n+11) ≤ 2*N+141 := by
  have hm : 4*n*(4*n)=2*(8*n*n) := by
    calc
      4*n*(4*n)=(4*4)*n*n := by ac_rfl
      _=(2*8)*n*n := rfl
      _=2*(8*n*n) := by ac_rfl
  have h₁ : 11*(4*n)=44*n := (Nat.mul_assoc 11 4 n).symm
  have h₂ : 4*n*11=44*n := by rw [Nat.mul_comm (4*n) 11,h₁]
  rw [Nat.mul_add,Nat.add_mul,Nat.add_mul,hm,h₁,h₂]
  omega

/-- The actual start is the computed finite state `snapshot n d`, not
an unspecified infinite extension of its finite trace. -/
theorem every_delay (N : Nat) :
    ∃ n d, 8*n*n+44*n≤N+10 ∧ d+N=physicalStart n ∧
      (4*n+11)*(4*n+11)≤2*N+141 ∧
      (snapshot n d).black.Nodup ∧ FiniteSupport (snapshot n d).toState.board ∧
      Paired (snapshot n d).toState N (N+25) ∧
      ∀ k, k≤N → Corridor n (run (snapshot n d).toState k) := by
  obtain ⟨n,hb,ht⟩ := choose_index N
  let d := physicalStart n-N
  have he : d+N=physicalStart n := by unfold d;omega
  refine ⟨n,d,hb,he,diameter_cost hb,(snapshot_length n d).1,(snapshot n d).finiteSupport,?_⟩
  rw [snapshot_state]
  exact at_delay n N d he

end LangtonsAnt.Shuttle
