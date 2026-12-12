import MotifGrowth
import FreshPeriod

/-!
# From a signed diagonal highway to a normalized motif frame

The phase origin is chosen so the arrival heading is north. Translation
then puts the ant at the origin. The transverse range in these coordinates
is exactly the range over one period, and its span is even.
-/

namespace LangtonsAnt.DiagonalStrip.Mean
open S120 DiagonalMultipleLanes TwoCellDiagonal

variable {P T S W m q i j : Nat} {s : State} {B : Int}

structure Frame (s : State) (m P q : Nat) : Prop where
  finite : FiniteSupport s.board
  origin : s.pos = (0,0)
  north : s.dir = .north
  positive : 0 < m
  period : 0 < P
  highway : HighwayFrom s 0 P (diagDrift m)
  span : topLayer P (readColor s) - botLayer P (readColor s) = ↑(2*q : Nat)

theorem Frame.consistent (f : Frame s m P q) : ConsistentWord P (readColor s) := by
  simpa using periodic_tail_consistent_at_start f.finite f.period f.highway

theorem Frame.drift (f : Frame s m P q) : wordDrift P (readColor s) = diagDrift m :=
  f.highway.word_drift f.origin f.north

theorem Frame.odd (f : Frame s m P q) :
    botLayer P (readColor s) % 2 = 1 ∧ topLayer P (readColor s) % 2 = 1 := by
  have hv : layer (wordDrift P (readColor s)) = 0 := by rw [f.drift, layer_diagDrift]
  exact ⟨botLayer_odd_of_layer_zero f.consistent hv, topLayer_odd_of_layer_zero f.consistent hv⟩

theorem Frame.frame_weight (f : Frame s m P q) (n : Nat) :
    weight (run s n).pos = layer (wordPos (readColor s) (n%P)) := by
  rw [f.highway.word_position n, wordPos_reads f.origin f.north]
  simp [weight, layer, addPoint, scalePoint, diagDrift, Int.mul_neg]
  omega

theorem Frame.bounds (f : Frame s m P q) (n : Nat) :
    botLayer P (readColor s) ≤ weight (run s n).pos ∧
      weight (run s n).pos ≤ botLayer P (readColor s) + ↑(2*q : Nat) := by
  rw [f.frame_weight]
  have hi := Nat.mod_lt n f.period
  have he := layer_le_topLayer (w := readColor s) hi
  have hw := f.span
  exact ⟨botLayer_le_layer hi, by omega⟩

theorem Frame.east (f : Frame s m P q) : EscapesEast s := by
  exact Fresh.east_of_period (W := 2*q) (B := botLayer P (readColor s))
    f.bounds f.period (by have := f.positive; omega : (0:Int) < m) f.highway

def center (s : State) := translate (negPoint s.pos) s

theorem center_pos (s : State) : (center s).pos = (0,0) := by
  apply Prod.ext <;> simp [center, translate, addPoint, negPoint] <;> omega

theorem center_weight (s : State) (i : Nat) :
    weight (run (center s) i).pos = weight (run s i).pos - weight s.pos := by
  rw [center, translate_run]
  simp only [translate, addPoint, negPoint, weight]
  omega

theorem transfer_back (s : State) (a : Nat) {v : Point}
    (hh : HighwayFrom (center (run s a)) T P v) :
    HighwayFrom s (a+T) P v := by
  intro n hn
  have he := hh (n-a) (by omega)
  rw [center, translate_run, translate_run, ← run_add, ← run_add,
    show a+(n-a+P) = n+P by omega, show a+(n-a) = n by omega] at he
  simp only [translate, addPoint, Prod.mk.injEq] at he
  refine ⟨?_, he.2⟩
  apply Prod.ext <;> dsimp <;> omega

theorem prepare (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W)
    (hp : 0 < P) (hm : 0 < m) (hh : HighwayFrom s T P (diagDrift m)) :
    ∃ a q, q ≤ W/2 ∧ Frame (center (run s a)) m P q := by
  have h0 := UnitDiagonal.highwayFrom_shift hh S
  have hc := periodic_tail_consistent_at_start hf hp h0
  obtain ⟨k,_,hk⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir hc hp
    (rotateDir (inverseRotation (run s (T+S)).dir) .north)
  let a := T+S+k
  let u := center (run s a)
  have hn : u.dir = .north := by
    change (run s (T+S+k)).dir = .north
    rw [UnitDiagonal.run_dir_wordTrace, hk, inverse_rotateDir]
  have hu : HighwayFrom u 0 P (diagDrift m) := by
    apply HighwayFrom.translate
    intro n _
    rw [← run_add, ← run_add, ← Nat.add_assoc]
    exact hh _ (by dsimp [a]; omega)
  have hfu : FiniteSupport u.board := finiteSupport_translate (finiteSupport_run s hf a) _
  have hcu : ConsistentWord P (readColor u) := by
    simpa using periodic_tail_consistent_at_start hfu hp hu
  have hwu (i : Nat) : layer (wordPos (readColor u) i) =
      weight (run s (a+i)).pos - weight (run s a).pos := by
    rw [wordPos_reads (center_pos _) hn]
    exact (center_weight (run s a) i).trans (by rw [run_add s a i])
  have hv : layer (wordDrift P (readColor u)) = 0 := by
    rw [hu.word_drift (center_pos _) hn, layer_diagDrift]
  obtain ⟨i,_,hi⟩ := exists_topLayer_phase (w := readColor u) hp
  obtain ⟨j,_,hj⟩ := exists_botLayer_phase (w := readColor u) hp
  rw [hwu] at hi hj
  have h1 := (hs (a+i) (by dsimp [a]; omega)).2
  have h2 := (hs (a+j) (by dsimp [a]; omega)).1
  have h3 := botLayer_odd_of_layer_zero hcu hv
  have h4 := topLayer_odd_of_layer_zero hcu hv
  have h5 := botLayer_le_topLayer (w := readColor u) hp
  let q := (topLayer P (readColor u) - botLayer P (readColor u)).toNat / 2
  have hq : q ≤ W/2 := by dsimp [q]; omega
  have hw : topLayer P (readColor u) - botLayer P (readColor u) = ↑(2*q : Nat) := by
    dsimp [q]; omega
  exact ⟨a, q, hq, hfu, center_pos _, hn, hm, hp, hu, hw⟩

end LangtonsAnt.DiagonalStrip.Mean
