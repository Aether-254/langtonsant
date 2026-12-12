import RecordCheck
import WallWhite

/-! A finite trace ending one step short of a putative upper record.
The last site is above the 11-row window and is a vertical arrival.
The only freshness requirement within the induction is one white cell
beyond the right edge; the roster test is conditional on exactly this bit. -/
namespace LangtonsAnt.Oblique.Record
open WidthTen Mirror

def mark (X B : Int) : Point := (X+9,B-X)

structure Stop (s : State) (X B : Int) (N : Nat) : Prop where
  clean : s.board (mark X B) = false
  cap : ∀ i, i < N → (run s i).pos.1 ≤ X+8
  band : ∀ i, i < N → X-1 ≤ (run s i).pos.1 → Bounded B (run s i)
  pos : (run s N).pos.1 = X+8
  height : weight (run s N).pos = B+11
  vertical : (run s N).dir.horizontal = false

variable {s : State} {X B : Int} {N n : Nat}

theorem Stop.after (h : Stop s X B N) (hn : n ≤ N) :
    Stop (run s n) X B (N-n) := by
  have hb : (run s n).board (mark X B) = false := by
    suffices aux : ∀ i ≤ N, (run s i).board (mark X B) = false from aux n hn
    intro i
    induction i with
    | zero => exact fun _ => h.clean
    | succ i ih =>
      intro hi
      have hh := h.cap i hi
      have hv : mark X B ≠ (run s i).pos := by intro he;rw [←he] at hh;simp [mark] at hh
      change flip (run s i).board (run s i).pos (mark X B) = false
      rw [flip_other _ hv,ih (by omega)]
  have he : run (run s n) (N-n) = run s N := by rw [←run_add,show n+(N-n)=N by omega]
  exact ⟨hb,fun i hi => by rw [←run_add]; exact h.cap _ (by omega),
    fun i hi => by rw [←run_add]; exact h.band _ (by omega),
    by rw [he,h.pos],by rw [he,h.height],by rw [he,h.vertical]⟩

theorem Stop.fresh_bit (h : Stop s X B N) {z : Nat}
    (hz : CellMask (X+1) B s.board z) : z.testBit 97 = false := by
  have hw : weight (mark X B) = B+9 := by simp only [mark,weight];omega
  have hc := hz (mark X B) (by simp only [mark];omega) (by omega) (by omega)
  rw [h.clean,hw,show (mark X B).1-(X+1) = 8 by simp only [mark];omega,
    show B+9-B = 9 by omega] at hc
  exact hc.symm

theorem Stop.room (h : Stop s X B N) (hx : s.pos.1 ≤ X+1) : 2 < N := by
  have := h.pos
  have := crossing_displacement s N
  omega

theorem Stop.corridor (h : Stop s X B N) (hx : s.pos.1 = X) :
    Corridor s X B 2 := fun i hi => h.band i (by have := h.room (by omega);omega)

private theorem trim_west {z f : Nat} {y : Int}
    (h : Physical X B f s (.west z y)) (hi : B+10 < weight (run s N).pos) :
    Physical X B (N+1) s (.west z y) := by
  induction N generalizing f s with
  | zero =>
    cases f with
    | zero => exact Outcome.noConfusion h
    | succ f =>
      rw [run_zero] at hi
      simp [Physical,hi] at h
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
  have hc := (go_exact hz (N+1) (.west z' y)).mpr (trim_west hp (by rw [h.height];omega))
  rw [hx,Int.sub_self] at hc
  obtain ⟨j,hj,_,hw⟩ := go_west_witness hx ha hz hc
  exact ⟨j,by omega,hw⟩

end LangtonsAnt.Oblique.Record
