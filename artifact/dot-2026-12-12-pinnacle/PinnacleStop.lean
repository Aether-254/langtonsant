import PinnacleTrace
import PinnacleCheck
import WallWhite

namespace LangtonsAnt.Oblique.Pinnacle
open WidthTen Mirror DiagonalStrip

structure Stop (s : State) (X B : Int) (N : Nat) : Prop where
  far : X+7 < (run s N).pos.1
  bad : ¬ Bounded B (run s N)
  band : ∀ i, i < N → X-1 ≤ (run s i).pos.1 → Bounded B (run s i)
  deny : (run s N).pos = pt X B 8 11 → (run s N).dir = .north →
    ¬ Burns X B (run s N).board

variable {s : State} {X B : Int} {N n : Nat}

theorem Stop.after (h : Stop s X B N) (hn : n ≤ N) :
    Stop (run s n) X B (N-n) := by
  have he : run (run s n) (N-n) = run s N := by rw [←run_add,show n+(N-n)=N by omega]
  exact ⟨by rw [he];exact h.far,by rw [he];exact h.bad,
    fun i hi => by rw [←run_add];exact h.band _ (by omega),by rw [he];exact h.deny⟩

theorem Stop.room (h : Stop s X B N) (hx : s.pos.1 ≤ X+1) : 2 < N := by
  have := h.far
  have := crossing_displacement s N
  omega

theorem Stop.corridor (h : Stop s X B N) (hx : s.pos.1 = X) :
    Corridor s X B 2 := fun i hi => h.band i (by have := h.room (by omega);omega)

private theorem trim_west {z f : Nat} {y : Int}
    (h : Physical X B f s (.west z y)) (hi : weight (run s N).pos < B ∨ B+10 < weight (run s N).pos) :
    Physical X B (N+1) s (.west z y) := by
  induction N generalizing f s with
  | zero =>
    cases f with
    | zero => exact Outcome.noConfusion h
    | succ f =>
      rw [run_zero] at hi
      rw [Physical,ite_eq_left hi] at h
      contradiction
  | succ N ih =>
    cases f with
    | zero => exact Outcome.noConfusion h
    | succ f =>
      by_cases hw : weight s.pos < B ∨ B+10 < weight s.pos
      · simp [Physical,hw] at h
      by_cases hx : s.pos.1 < X
      · rw [Physical,ite_eq_right hw,ite_eq_left hx] at h ⊢
        exact h
      rw [Physical,ite_eq_right hw,ite_eq_right hx] at h ⊢
      rcases h with ⟨_,he⟩|⟨hn,h'⟩
      · exact Outcome.noConfusion he
      have hr : run (step s) N = run s (N+1) := by
        simpa only [show run s 1 = step s by rfl,Nat.add_comm] using (run_add s 1 N).symm
      exact .inr ⟨hn,ih h' (by rw [hr]; exact hi)⟩

theorem Stop.west {z z' f a : Nat} {y : Int} (h : Stop s X B N)
    (hx : s.pos.1 = X+1) (ha : ColMask X B s.board a) (hz : CellMask (X+1) B s.board z)
    (he : go f z 0 (weight s.pos-B) s.dir = .west z' y) :
    ∃ j ≤ N, (run s j).pos.1=X ∧ (run s j).dir=.west ∧
      weight (run s j).pos-B = y ∧ ColMask X B (run s j).board a ∧
      CellMask (X+1) B (run s j).board z' := by
  have hp := (go_exact hz f (.west z' y)).mp (by simpa only [hx,Int.sub_self] using he)
  have hc := (go_exact hz (N+1) (.west z' y)).mpr (trim_west hp (by have := h.bad;unfold Bounded at this;omega))
  rw [hx,Int.sub_self] at hc
  obtain ⟨j,hj,_,hw⟩ := go_west_witness hx ha hz hc
  exact ⟨j,by omega,hw⟩

end LangtonsAnt.Oblique.Pinnacle
