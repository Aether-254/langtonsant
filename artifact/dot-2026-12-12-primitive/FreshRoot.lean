import FreshPeriod
import DiagonalStripExactClassification
import RootTail

/-!
The projection from an eventual strip will keep only a *least* positive
read period. Here we prove that geometry and the quantitative bounds
descend from a nonminimal pumping witness to its primitive root.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh
open RootWord

def prefixBits (p : Nat) (w : Nat → Bool) := (List.range p).map w

theorem prefix_length (p : Nat) (w : Nat → Bool) :
    (prefixBits p w).length = p := by simp [prefixBits]

theorem prefix_cyclic {p : Nat} {w : Nat → Bool} (hp : 0 < p) (hr : ReadPeriod p w) :
    cyclicBits (prefixBits p w) = w := by
  funext i
  rw [cyclicBits, prefix_length, prefixBits, List.getElem?_map,
    List.getElem?_range (Nat.mod_lt i hp)]
  exact hr.mod_eq i

def Shape (W p : Nat) (w : Nat → Bool) : Prop :=
  ∃ a : Bool, transverse a (wordDrift p w) = 0 ∧
    ∀ i < p, ∀ j < p,
      transverse a (wordPos w i) - transverse a (wordPos w j) ≤ (W:Int)

theorem shape_cut {s : State} {W t q : Nat} {m B : Int} {w : Nat → Bool}
    (hq : 0 < q) (hper : ReadPeriod q w)
    (hh : HighwayFrom s t q (m,-m)) (hw : ∀ i, readColor s (t+i) = w i)
    (hs : ∀ i, B ≤ weight (run s (t+i)).pos ∧ weight (run s (t+i)).pos ≤ B+W) :
    Shape W q w := by
  have hc := prefix_cyclic hq hper
  have hg := checkDiagonalGeometry_of_tail (b := prefixBits q w)
    (by rw [prefix_length]; exact hh) (by rw [hc]; exact hw) hs
  have := (checkDiagonalGeometry_iff W _).1 hg
  rw [prefix_length,hc] at this
  exact this

theorem Shape.diag {W q : Nat} {w : Nat → Bool} (h : Shape W q w) :
    (wordDrift q w).2.natAbs = (wordDrift q w).1.natAbs := by
  obtain ⟨a,ha,_⟩ := h
  unfold transverse at ha
  split at ha <;> omega

theorem Shape.root {W q p : Nat} {w : Nat → Bool} (h : Shape W q w)
    (hq : 0 < q) (hp : 0 < p) (hdiv : p ∣ q)
    (hscale : wordDrift q w = scalePoint (wordDrift p w) (q/p : Nat)) :
    Shape W p w := by
  obtain ⟨a,ha,hb⟩ := h
  have hpq := Nat.le_of_dvd hq hdiv
  have hd : (↑(q/p) : Int) ≠ 0 := by have := Nat.div_pos hpq hp; omega
  refine ⟨a,?_,fun i hi j hj => hb i (by omega) j (by omega)⟩
  have he : (↑(q/p) : Int) * transverse a (wordDrift p w) = 0 := by
    rw [hscale] at ha
    cases a <;> simpa only [transverse, Bool.false_eq_true, ite_true, ite_false,
      scalePoint, Int.mul_add, Int.mul_sub] using ha
  exact (Int.mul_eq_zero.mp he).resolve_left hd

theorem drift_size {s : State} {t q : Nat} {m : Int} {w : Nat → Bool}
    (hh : HighwayFrom s t q (m,-m)) (hw : ∀ i, readColor s (t+i) = w i) :
    (wordDrift q w).1.natAbs = m.natAbs := by
  let u := run s t
  let v := normalize u.dir u.pos u
  have h : HighwayFrom u 0 q (m,-m) := by
    intro n _
    simpa only [u, ← run_add, Nat.add_assoc] using hh (t+n) (by omega)
  have h' : HighwayFrom v 0 q (rotatePoint (inverseRotation u.dir) (m,-m)) :=
    (h.translate (negPoint u.pos)).rotate (inverseRotation u.dir)
  have hv : v.pos = (0,0) := by
    change rotatePoint (inverseRotation u.dir) (addPoint (negPoint u.pos) u.pos) = _
    have he : addPoint (negPoint u.pos) u.pos = (0,0) := by
      apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
    rw [he,rotatePoint_zero]
  have hd : v.dir = .north := by
    change rotateDir (inverseRotation u.dir) u.dir = .north
    simpa only [rotateDir_north] using rotateDir_inverse u.dir .north
  have hr : readColor v = w := by
    funext i
    rw [show readColor v i = readColor u i from normalize_readColor _ _ _ _, ← hw]
    simp only [u,readColor,run_add]
  rw [← hr,h'.word_drift hv hd]
  cases inverseRotation u.dir <;> simp [rotatePoint]

def magnitude (p : Nat) (w : Nat → Bool) := (wordDrift p w).1.natAbs

structure RootBounds (W p : Nat) (w : Nat → Bool) : Prop where
  least : LeastReadPeriod p w
  consistent : ConsistentWord p w
  shape : Shape W p w
  nonunit : 2 ≤ magnitude p w
  small : magnitude p w ≤ quotaLimit W
  low : 8 * magnitude p w ≤ p
  high : p ≤ magnitude p w * coefficient W

theorem root_bounds {W q p : Nat} {w : Nat → Bool}
    (h : ConsistentWord q w) (hq : 0 < q) (hr : ReadPeriod q w)
    (hg : Shape W q w) (hm : magnitude q w ≤ quotaLimit W)
    (hs : q ≤ magnitude q w * coefficient W) (hp : LeastReadPeriod p w) :
    RootBounds W p w := by
  have hd := hp.dvd hr
  have hle := Nat.le_of_dvd hq hd
  have hk := Nat.div_pos hle hp.1
  obtain ⟨hc,he⟩ := root_word h hq hp.1 hd hp.2.1
  have hshape := hg.root hq hp.1 hd he
  have hdiag := hshape.diag
  have he' : magnitude q w = (q/p) * magnitude p w := by
    rw [magnitude,he]
    simp only [scalePoint,Int.natAbs_mul,Int.natAbs_natCast,magnitude]
  refine ⟨hp,hc,hshape,?_,?_,?_,?_⟩
  · have hn := hc.2.1
    have hu := _root_.UnitDiagonal.consistentWord_not_unitDiagonal' hc
    unfold _root_.UnitDiagonal.UnitDiagonalDrift at hu
    unfold magnitude
    by_cases hzero : (wordDrift p w).1 = 0
    · exact False.elim (hn (Prod.ext hzero (by omega)))
    omega
  · rw [he'] at hm
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hk) hm
  · have hh := hc.four_mul_driftL1_le hp.1
    unfold driftL1 at hh
    unfold magnitude
    omega
  · rw [he',Nat.mul_assoc] at hs
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.div_mul_cancel hd]
    exact hs

#print axioms shape_cut
#print axioms drift_size
#print axioms root_bounds
end LangtonsAnt.DiagonalStrip.Fresh
