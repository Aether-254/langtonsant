import ObliquePadding

/-! Sliding a fresh cut one column at a time, with a separately chosen
vertical origin on each cut. A collision bounds horizontal displacement
without assuming the direction, slope or scale of the sought period. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip EastExcursionReplay

variable {s : State} {r W : Nat}

def driftCap (r W : Nat) := (slots r W) ^ (entryCap r W)

def readCycle (s : State) (t p : Nat) :=
  ∀ j, readColor s (t+j+p) = readColor s (t+j)

theorem Cone.pump (h : Cone s r W) (hf : FiniteSupport s.board) (he : EscapesEast s) :
    ∃ t p : Nat, ∃ m n : Int, 0 < p ∧ 0 < m ∧ m.natAbs ≤ driftCap r W ∧
      HighwayFrom s t p (m,n) ∧ readCycle s t p := by
  classical
  obtain ⟨X,h0,hw⟩ := fresh_east_cut hf
  let cut := fun i : Nat => X + i
  let A := alphabet r W
  let K := entryCap r W
  let tr := fun i => Classical.choice (h.trace (cut i) (by unfold cut; omega) he)
  let code := fun i => (tr i).seq ++ padding (tr i).seq K
  have hc (i : Nat) : code i ∈ blocks A K :=
    pad_mem (tr i).mem (replay_nonempty (tr i).replay)
  obtain ⟨i,j,hij,hj,heq⟩ := finite_range_collision_bounded (blocks A K) code hc
  let u := (tr i).time
  let v := (tr j).time
  let Y := (tr i).origin
  let Z := (tr j).origin
  have hcuts : cut i < cut j := by dsimp [cut]; omega
  have hb : Boards 0 (shift (cut i) Y s).board (shift (cut j) Z s).board := by
    intro p hp
    change s.board (subPoint p (-(cut i),-Y)) = s.board (subPoint p (-(cut j),-Z))
    rw [hw _ (by dsimp [subPoint,cut]; omega), hw _ (by dsimp [subPoint,cut]; omega)]
  have ri : Replay 0 (shift (cut i) Y s).board (tr i).seq (shift (cut i) Y (run s u)) :=
    (tr i).replay
  have rj : Replay 0 (shift (cut j) Z s).board (tr i).seq (shift (cut j) Z (run s v)) := by
    have hs := replay_equal_of_common hb ri (tr j).replay (padding (tr i).seq K)
      (padding (tr j).seq K) heq
    rw [hs]
    exact (tr j).replay
  have huv : u < v := by
    by_cases hn : v ≤ u
    · have ha := ri.final_position.1
      change -(cut i) + (run s u).pos.1 = 0 at ha
      have hz := rj.final_position.2 (u-v)
      rw [translate_run, ← run_add s v (u-v), show v+(u-v)=u by omega] at hz
      have hh := (shift_east _ _ _).mp hz
      change cut j ≤ (run s u).pos.1 at hh
      omega
    · omega
  let m := cut j - cut i
  have hm : 0 < m := by dsimp [m]; omega
  have hj' : j ≤ driftCap r W := by simpa [driftCap,blocks_length,A,alphabet,K] using hj
  have hlim : m.natAbs ≤ driftCap r W := by dsimp [m,cut]; omega
  refine ⟨u,v-u,m,Z-Y,by omega,hm,hlim,?_,?_⟩
  · intro n hn
    let k := n-u
    have ha := replay_agrees hb ri rj k
    rw [translate_run, translate_run, ← run_add s u k, ← run_add s v k,
      show u+k=n by dsimp [k]; omega,
      show v+k=n+(v-u) by dsimp [k]; omega] at ha
    obtain ⟨hpos,hdir,_⟩ := ha
    simp only [translate, addPoint, Prod.mk.injEq] at hpos hdir
    refine ⟨?_,hdir.symm⟩
    apply Prod.ext <;> dsimp [m] <;> omega
  · intro k
    have hs := ri.final_position.2 k
    have ha := read_of_agrees (replay_agrees hb ri rj k) hs
    have hrd : readColor (shift (cut i) Y (run s u)) k =
        readColor (shift (cut j) Z (run s v)) k := ha
    rw [translate_readColor, translate_readColor] at hrd
    have heq' : readColor s (u+k) = readColor s (v+k) := by
      simpa only [readColor, run_add s u k, run_add s v k] using hrd
    rw [show u+k+(v-u)=v+k by omega]
    exact heq'.symm

end LangtonsAnt.Oblique
