import TrafficDepth
import FlightBudget

/-!
# A period budget between adjacent launches

Two consecutive east entries at the same far cut are separated by a
positive multiple of four. Their delay plus twice the longitudinal
drift does not exceed P. The transverse separation must fit both arcs
of the period, one ending at the second launch and the other at the
translated first launch. The span of the intervening excursion satisfies
a stronger estimate because it must also reach the west side of the cut.
-/

namespace LangtonsAnt.FreshPieces
open EastExcursionReplay

variable {s : State} {T P e b i r : Nat} {X : Int} {v : Point}

def AdjacentEast (s : State) (X : Int) (e b : Nat) : Prop :=
  Crossing X s e ∧ Crossing X s b ∧ e<b ∧ ∀ i, e<i → i<b → ¬ Crossing X s i

theorem adjacent_before {c : Nat} (he : Crossing X s e) (hc : Crossing X s c)
    (hec : e<c) : ∃ b≤c, AdjacentEast s X e b := by
  obtain ⟨b,hb,⟨heb,hcross⟩,hmin⟩ :=
    least_witness (fun k => e<k ∧ Crossing X s k) c ⟨hec,hc⟩
  exact ⟨b,hb,he,hcross,heb,fun i hi hi' h => hmin i hi' ⟨hi,h⟩⟩

private theorem axis_residue (s : State) (N : Nat) :
    ((N:Int)+2*(run s N).pos.1+axisTick (run s N))%4=(2*s.pos.1+axisTick s)%4 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep (q : State) :
        (1+2*(step q).pos.1+axisTick (step q))%4=(2*q.pos.1+axisTick q)%4 := by
      cases hd : q.dir <;> cases hc : q.board q.pos <;>
        simp [step,axisTick,hd,hc,turn,Direction.left,Direction.right,Direction.horizontal,move] <;> omega
    have := hstep (run s n)
    rw [run_succ]
    omega

theorem east_gap_residue (he : Crossing X s e) (hb : Crossing X s b) :
    e%4=b%4 := by
  have h₁ := axis_residue s (e+1)
  have h₂ := axis_residue s (b+1)
  obtain ⟨hx,hd⟩ := crossing_pose he
  obtain ⟨hx',hd'⟩ := crossing_pose hb
  simp only [axisTick,hx,hx',hd,hd',Direction.horizontal,ite_true] at h₁ h₂
  omega

theorem AdjacentEast.before_copy (a : AdjacentEast s X e b)
    (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P) (hc : Beyond s T P X) :
    b≤e+P := by
  obtain ⟨he,hb,heb,hn⟩ := a
  have hcount : 0<eastCount s b X :=
    List.length_pos_iff_exists_mem.mpr ⟨e,mem_eastEntries.mpr ⟨heb,he⟩⟩
  have hw := Int.lt_of_not_ge hb.1
  have hs := east_count_strict_by_drift h hm hp hc (by omega : (run s b).pos.1<X+v.1) hcount
  rw [east_count_shift h hm hc] at hs
  apply Nat.le_of_not_lt
  intro hlate
  have hnd : (eastEntries X s b).Nodup := List.filter_sublist.nodup List.nodup_range
  have hsub : eastEntries X s b ⊆ eastEntries X s (b-P) := by
    intro i hi
    obtain ⟨hib,hi'⟩ := mem_eastEntries.mp hi
    have hi'' : i≤e := Nat.le_of_not_gt (fun hei => hn i hei hib hi')
    exact mem_eastEntries.mpr ⟨by omega,hi'⟩
  exact Nat.not_lt_of_ge (hnd.length_le_of_subset hsub) hs

private theorem crossing_after_prefix (hc : Beyond s T P X) (he : Crossing X s e) : T≤e+1 := by
  by_cases h : e+1≤T+P
  · exact (Int.not_lt_of_ge he.2 (hc _ h)).elim
  omega

/-- Horizontal and vertical travel between two east heads. -/
private theorem between_heads {i j : Nat} (s : State) (hij : i≤j)
    (hi : (run s i).dir=.east) (hj : (run s j).dir=.east) :
    2*((run s j).pos.1-(run s i).pos.1) ≤ (j:Int)-i ∧
    2*((run s j).pos.2-(run s i).pos.2) ≤ (j:Int)-i ∧
    2*((run s i).pos.2-(run s j).pos.2) ≤ (j:Int)-i := by
  have hx := x_move_budget (run s i) (j-i)
  have hy := x_move_budget (rotateState .east (run s i)) (j-i)
  rw [←run_add,Nat.add_sub_of_le hij] at hx
  rw [rotate_run,←run_add,Nat.add_sub_of_le hij] at hy
  simp only [axisTick,rotateState,rotatePoint,rotateDir,hi,hj,Direction.right,
    Direction.horizontal,ite_true,Bool.false_eq_true,ite_false] at hx hy
  omega

/-- Arithmetic constraints on consecutive transverse launch ordinates. -/
theorem AdjacentEast.window (a : AdjacentEast s X e b)
    (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P) (hc : Beyond s T P X) :
    let d := (b:Int)-e
    let y := (run s (b+1)).pos.2-(run s (e+1)).pos.2
    4≤d ∧ d%4=0 ∧ d+2*v.1≤P ∧ -d≤2*y ∧ 2*y≤d ∧
      d-(P:Int)≤2*(v.2-y) ∧ 2*(v.2-y)≤(P:Int)-d := by
  have he := a.before_copy h hm hp hc
  obtain ⟨h₁,h₂,h₃,_⟩ := a
  obtain ⟨hx,hd⟩ := crossing_pose h₁
  obtain ⟨hx',hd'⟩ := crossing_pose h₂
  have hr := east_gap_residue h₁ h₂
  obtain ⟨hs,hd''⟩ := h (e+1) (crossing_after_prefix hc h₁)
  have hm₁ := between_heads s (by omega) hd hd'
  have hm₂ := between_heads s (by omega) hd' (hd''.trans hd)
  rw [hs] at hm₂
  have ex : (run s (e+1)).pos.1=X := congrArg Prod.fst hx
  have bx : (run s (b+1)).pos.1=X := congrArg Prod.fst hx'
  dsimp only at hm₂ ⊢
  omega

/-- The head must be west at b, before re-entering at b+1. -/
theorem AdjacentEast.peak (a : AdjacentEast s X e b) (hl : e+1≤i) (hu : i≤b) :
    4*((run s i).pos.1-X)+4 ≤ (b:Int)-e := by
  obtain ⟨he,hb,_,_⟩ := a
  have hw := Int.lt_of_not_ge hb.1
  have hr := east_gap_residue he hb
  obtain ⟨hx,hd⟩ := crossing_pose he
  have h := x_peak_budget (run s (e+1)) (show i-(e+1)≤b-(e+1) by omega)
  rw [←run_add,←run_add,Nat.add_sub_of_le hl,Nat.add_sub_of_le (show e+1≤b by omega),
    hx] at h
  have hstart : axisTick (run s (e+1))=1 := by simp only [axisTick,hd,Direction.horizontal,ite_true]
  have hend : axisTick (run s b)≤1 := by unfold axisTick; split <;> omega
  omega

/-- For any return within a period, not necessarily at the next launch,
the axis-tick corrections at the return cancel exactly. -/
theorem returning_peak_budget (h : HighwayFrom s T P v) (he : Crossing X s e)
    (ht : T≤e+1) (hi : e+1≤i) (hir : i≤r) (hr : r≤e+1+P)
    (hw : (run s r).pos.1<X) :
    4*((run s i).pos.1-X)+4+2*v.1 ≤ (P:Int) := by
  have hx : (run s (e+1)).pos.1=X := congrArg Prod.fst (crossing_pose he).1
  obtain ⟨hshift,hdir⟩ := h (e+1) ht
  have h₁ := x_peak_budget (run s (e+1)) (show i-(e+1)≤r-(e+1) by omega)
  have h₂ := (x_move_budget (run s r) (e+1+P-r)).1
  rw [←run_add,←run_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le (show e+1≤r by omega),hx] at h₁
  rw [←run_add,Nat.add_sub_of_le hr,hshift,hx] at h₂
  simp only [axisTick,hdir] at h₁ h₂
  omega

theorem earlier_launch_peak (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P)
    (he : Crossing X s e) (ht : T≤e+1) (heb : e<b) (hl : LastEastCrossing s X b) :
    ∃ r, e+1≤r ∧ r≤b ∧ (run s r).pos.1<X ∧
      ∀ i, e+1≤i → i<r → X≤(run s i).pos.1 ∧ 4*((run s i).pos.1-X)+4+2*v.1≤(P:Int) := by
  obtain ⟨r,hr,hr',hrt,hw,hg⟩ := earlier_crossing_returns_before_period h hm hp ht heb hl
  have hwest := Int.lt_of_not_ge hw
  exact ⟨r,hr,hr',hwest,fun i hi hi' =>
    ⟨hg _ hi hi',returning_peak_budget h he ht hi (by omega) (Nat.le_of_lt hrt) hwest⟩⟩

#print axioms east_gap_residue
#print axioms AdjacentEast.window
#print axioms AdjacentEast.peak
#print axioms returning_peak_budget
#print axioms earlier_launch_peak

end LangtonsAnt.FreshPieces
