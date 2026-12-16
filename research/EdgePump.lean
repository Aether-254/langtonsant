import EdgeTrace
import ObliqueTube

/-!
Within a common window a horizontal displacement of m changes the
local vertical origin by exactly -m. Thus a collision forces a diagonal
translation even if no global bound on x+y was assumed.
-/
namespace LangtonsAnt.Oblique.Flow
open DiagonalStrip EastExcursionReplay

variable {s : State} {A B X Z Y : Int}

theorem collision {rate : Nat → Nat} (hx : X < Z) (f : ∀ p : Point, X ≤ p.1 → s.board p=false)
    (a : Signature s X Y rate) (b : Signature s Z Y rate) (hc : a.seq ++ a.tail = b.seq ++ b.tail) :
    ∃ t P : Nat, 0 < P ∧ HighwayFrom s t P (Z-X,-(Z-X)) := by
  have hb : Boards 0 (shift X (Y-X) s).board (shift Z (Y-Z) s).board := by
    intro p hp
    change s.board (subPoint p (-X,-(Y-X))) = s.board (subPoint p (-Z,-(Y-Z)))
    rw [f _ (by dsimp [subPoint];omega),f _ (by dsimp [subPoint];omega)]
  have heq := Fresh.padded_replay_injective hb a.replay b.replay hc
  have rb : Replay 0 (shift Z (Y-Z) s).board a.seq (shift Z (Y-Z) (run s b.time)) := by
    rw [heq];exact b.replay
  have ht : a.time < b.time := by
    by_cases hn : b.time ≤ a.time
    · have ha := a.replay.final_position.1
      change -X + (run s a.time).pos.1 = 0 at ha
      have hz := rb.final_position.2 (a.time-b.time)
      rw [translate_run,←run_add s b.time (a.time-b.time),show b.time+(a.time-b.time)=a.time by omega] at hz
      have := (shift_east _ _ _).mp hz
      unfold East at this
      omega
    omega
  refine ⟨a.time,b.time-a.time,by omega,?_⟩
  intro n hn
  have hr := replay_agrees hb a.replay rb (n-a.time)
  rw [translate_run,translate_run,←run_add s a.time (n-a.time),←run_add s b.time (n-a.time),
    show a.time+(n-a.time)=n by omega,show b.time+(n-a.time)=n+(b.time-a.time) by omega] at hr
  obtain ⟨hp,hd,_⟩ := hr
  simp only [translate,addPoint,Prod.mk.injEq] at hp hd
  exact ⟨Prod.ext (by omega) (by omega),hd.symm⟩

theorem Sill.pump_for {rate : Nat → Nat} (w : Sill s A B Y) (hc : Controls rate)
    (f : ∀ p : Point, A ≤ p.1 → s.board p=false)
    (he : EscapesEast s) (hsize : A+14+limitFor rate ≤ B) :
    ∃ (t P : Nat) (m : Int), 0 < P ∧ 0 < m ∧ HighwayFrom s t P (m,-m) := by
  classical
  let cut (i : Nat) := A+7+(min i (limitFor rate) : Nat)
  let tr (i : Nat) := Classical.choice (w.trace_for (X:=cut i) hc
    (by unfold cut;omega) (by unfold cut;omega) he)
  let code (i : Nat) := (tr i).seq ++ (tr i).tail
  have ok (i : Nat) : code i ∈ catalogueFor rate := (tr i).valid
  obtain ⟨i,j,hij,hj,h⟩ := finite_range_collision_bounded (catalogueFor rate) code ok
  rw [catalogueFor_length] at hj
  have hcut : cut i < cut j := by unfold cut;omega
  obtain ⟨t,P,hP,hh⟩ := collision hcut (fun p hp => f p (by unfold cut at hp;omega))
    (tr i) (tr j) h
  exact ⟨t,P,_,hP,by omega,hh⟩

theorem Sill.short_for {rate : Nat → Nat} {a b T W : Nat} {L : Int}
    (w : Sill s A B Y) (hc : Controls rate)
    (f : ∀ p : Point, A ≤ p.1 → s.board p=false) (he : EscapesEast s)
    (h : Tube s T a b L W) (hn : a ≠ b) : B < A+14+limitFor rate := by
  by_cases hs : A+14+limitFor rate ≤ B
  · obtain ⟨_,_,m,_,hm,hh⟩ := w.pump_for hc f he hs
    have hv := h.tangent hh
    simp only [linear,Int.mul_neg] at hv
    have ha : (a:Int)*m=(b:Int)*m := by omega
    have := Int.eq_of_mul_eq_mul_right (by omega : m ≠ 0) ha
    omega
  omega

theorem Sill.pump (w : Sill s A B Y) (hb : Budgets)
    (f : ∀ p : Point, A ≤ p.1 → s.board p=false)
    (he : EscapesEast s) (hsize : A+14+limit ≤ B) :
    ∃ (t P : Nat) (m : Int), 0 < P ∧ 0 < m ∧ HighwayFrom s t P (m,-m) :=
  w.pump_for hb.controls f he hsize

theorem Sill.short {a b T W : Nat} {L : Int} (w : Sill s A B Y) (hb : Budgets)
    (f : ∀ p : Point, A ≤ p.1 → s.board p=false) (he : EscapesEast s)
    (h : Tube s T a b L W) (hn : a ≠ b) : B < A+14+limit :=
  w.short_for hb.controls f he h hn

#print axioms Sill.pump
#print axioms Sill.short
end LangtonsAnt.Oblique.Flow
