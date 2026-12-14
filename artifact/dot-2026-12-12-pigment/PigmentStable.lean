import PigmentWake
import WidthTenConjecture
import DiagonalStripVisits

/-!
# Eventual stabilization of a black-list-only flag

This is convergence along each trajectory. There is no bound here on
when the flag stabilizes, so a negative result is not a certificate.
The positive finite-time test carries an explicit radius comparison.
-/
namespace LangtonsAnt.Pigment
open Palette DiagonalStrip
set_option maxHeartbeats 0

private theorem forward {s : State} {T : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (he : EscapesEast s) (i : Nat) (hi : i≥T) :
    (run s i).pos.1≤(run s (i+104)).pos.1 := by
  have shift (t : Nat) (ht : T≤t) :
      (run s (t+104)).pos.1=(run s t).pos.1+v.1 := congrArg Prod.fst (h t ht).1
  by_cases nonneg : 0≤v.1
  · have g := shift i hi
    omega
  have below (k : Nat) : (run s (T+104*k)).pos.1≤(run s T).pos.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,shift _ (by omega)]
      omega
  obtain ⟨N,hn⟩ := he (run s T).pos.1
  have a := hn (T+104*N) (by omega)
  have b := below N
  omega

private theorem coast_of_east {s : State} {B : Int} {T : Nat} {r : Direction}
    (hs : EventuallyStandard s)
    (h : ∀ n≥T, B≤weight (run (rotateState r s) n).pos ∧
      weight (run (rotateState r s) n).pos≤B+10) (east : EscapesEast (rotateState r s)) :
    ∃ k, Coast (rotateState r s) B k := by
  obtain ⟨t,v,_,hw⟩ := hs
  obtain ⟨m,hm⟩ := east 0
  refine ⟨T+t+m,fun i hi => h i (by omega),?_,?_,east⟩
  · intro i hi
    have a := hm i (by omega)
    omega
  intro i hi
  exact forward (hw.rotate r).1 east i (by omega)

theorem has_coast {s : State} (hs : EventuallyStandard s) :
    ∃ r : Direction, ∃ B : Int, ∃ T : Nat, Coast (rotateState r s) B T := by
  obtain ⟨r,B,T,h⟩ := WidthTen.standard_captured_ten hs
  have hb : ∀ i≥T, B≤weight (run (rotateState r s) i).pos ∧
      weight (run (rotateState r s) i).pos≤B+(10:Nat) := by
    intro i hi
    have g := h i hi
    omega
  rcases strip_tail_escapes_one_end _ B 10 T hb with he|hw
  · exact ⟨r,B,coast_of_east hs h he⟩
  let u := r.right.right
  have neg (i : Nat) :
      (run (rotateState u s) i).pos.1= -(run (rotateState r s) i).pos.1 ∧
      (run (rotateState u s) i).pos.2= -(run (rotateState r s) i).pos.2 := by
    rw [rotate_run,rotate_run]
    unfold u
    cases r <;> simp [rotateState,rotatePoint,Direction.right]
  refine ⟨u,-B-10,coast_of_east (T:=T) hs ?_ ?_⟩
  · intro i hi
    have g := h i hi
    have k := neg i
    unfold weight at g ⊢
    omega
  intro x
  obtain ⟨N,g⟩ := hw (-x)
  refine ⟨N,?_⟩
  intro i hi
  have e := g i hi
  have k := neg i
  omega

theorem flag_late {s : FiniteState} (h : EventuallyStandard s.toState) :
    ∃ N, ∀ n≥N, flag (s.run n).black=true := by
  obtain ⟨r,B,T,hs⟩ := has_coast h
  rw [←FiniteState.toState_rotate] at hs
  obtain ⟨N,hN⟩ := hs.lookout_late
  refine ⟨N,?_⟩
  intro n hn
  exact flag_iff.mpr ⟨r,hN n hn _ (rotate_later (s.toState_run n).symm r)⟩

theorem flag_limit (rule : RouteRule) (s : FiniteState) :
    ∃ N, ∀ n≥N, (flag (s.run n).black=true ↔ EventuallyStandard s.toState) := by
  by_cases h : EventuallyStandard s.toState
  · obtain ⟨N,hN⟩ := flag_late h
    exact ⟨N,fun n hn => ⟨fun _ => h,fun _ => hN n hn⟩⟩
  obtain ⟨N,hN⟩ := extent_grows s (2*radius s)
  refine ⟨N,?_⟩
  intro n hn
  exact ⟨fun good => flag_sound rule ⟨n,(s.toState_run n).symm⟩
    (Nat.le_of_lt (hN n hn)) good,fun e => (h e).elim⟩

theorem flag_witness (rule : RouteRule) (s : FiniteState) :
    EventuallyStandard s.toState ↔
      ∃ n, 2*radius s≤extent (s.run n).black ∧ flag (s.run n).black=true := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := flag_late h
    obtain ⟨M,hM⟩ := extent_grows s (2*radius s)
    exact ⟨N+M,Nat.le_of_lt (hM _ (by omega)),hN _ (by omega)⟩
  rintro ⟨n,large,yes⟩
  exact flag_sound rule ⟨n,(s.toState_run n).symm⟩ large yes

#print axioms has_coast
#print axioms flag_late
#print axioms flag_limit
#print axioms flag_witness
end LangtonsAnt.Pigment
