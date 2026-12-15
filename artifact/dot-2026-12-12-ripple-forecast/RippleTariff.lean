import RipplePigeon

/-!
# Charging physical bands against first-visit phases

The distinctness used below is modulo *all integer multiples* of the
full displacement, not just distinctness inside one period.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {a : State} {U T P i j m W r d : Nat} {v : Point} {L : Int}

theorem rotate_scale (q : Direction) (v : Point) (z : Int) :
    rotatePoint q (scalePoint v z)=scalePoint (rotatePoint q v) z := by
  cases q <;> simp [scalePoint,rotatePoint,Int.mul_neg]

theorem rotate_class (q : Direction) {p s : Point} (h : Drift.SameClass v p s) :
    Drift.SameClass (rotatePoint q v) (rotatePoint q p) (rotatePoint q s) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,by rw [rotatePoint_add,rotate_scale]⟩

theorem rank_separate (hr : HighwayFrom a T P v) (hp : 0<P)
    (hi : i∈rankZeroReps P (readColor (run a T)))
    (hj : j∈rankZeroReps P (readColor (run a T))) (ne : i≠j) :
    ¬Drift.SameClass v (run a (T+i)).pos (run a (T+j)).pos := by
  let b := run a T
  have hc : HighwayFrom (canonical b) 0 P (rotatePoint (inverseRotation b.dir) v) :=
    ((onset hr).translate (negPoint b.pos)).rotate (inverseRotation b.dir)
  have hd : wordDrift P (readColor b)=rotatePoint (inverseRotation b.dir) v := by
    have he : readColor (canonical b)=readColor b := funext (normalize_readColor b.dir b.pos b)
    rw [←he,hc.word_drift (canonical_pos _) (canonical_dir _)]
  have hv : wordDrift P (readColor b) ≠ (0,0) := hd.symm ▸ hc.drift_ne_zero hp
  rw [run_add,run_add]
  rintro ⟨z,hz⟩
  apply rankZeroReps_not_sameClass hv hi hj ne
  refine ⟨z,?_⟩
  change wordPos (readColor b) j=addPoint (wordPos (readColor b) i)
    (scalePoint (wordDrift P (readColor b)) z)
  change (run b j).pos=addPoint (run b i).pos (scalePoint v z) at hz
  rw [canonical_coordinate,canonical_coordinate,hd,hz,←addPoint_assoc,rotatePoint_add,rotate_scale]

theorem Profile.tariff_sub (h : Profile a U) (hr : HighwayFrom a T P v) (hp : 0<P)
    (hm : m∣104) (b : Nat) (height lane : Point → Int)
    (hc : ∀ p q, height p=height q → lane p=lane q → Drift.SameClass v p q)
    (hl : ∀ i, i<P → (offset104 U T+i)%m=b →
      0≤lane (run a (T+i)).pos ∧ lane (run a (T+i)).pos<d)
    (hh : ∀ i, i<P → L≤height (run a (T+i)).pos ∧ height (run a (T+i)).pos≤L+W)
    (hrow : ∀ i, i<P → (offset104 U T+i)%m=b → (height (run a (T+i)).pos-L)%2=r) :
    share m b*(P/104)≤d*rows W r := by
  rw [←h.census hr hp hm b]
  apply strip_bound height lane v (fun i => (run a (T+i)).pos) hc
  · exact (rankZeroReps_nodup _ _).filter _
  · intro i hi j hj ne
    exact rank_separate hr hp (List.mem_filter.mp hi).1 (List.mem_filter.mp hj).1 ne
  · intro i hi
    obtain ⟨hi,hb⟩ := List.mem_filter.mp hi
    exact hl i (mem_rankZeroReps.mp hi).1 (of_decide_eq_true hb)
  · intro i hi
    exact hh i (mem_rankZeroReps.mp (List.mem_filter.mp hi).1).1
  · intro i hi
    obtain ⟨hi,hb⟩ := List.mem_filter.mp hi
    exact hrow i (mem_rankZeroReps.mp hi).1 (of_decide_eq_true hb)

theorem Profile.tariff (h : Profile a U) (hr : HighwayFrom a T P v) (hp : 0<P)
    (hm : m∣104) (b : Nat) (height lane : Point → Int)
    (hc : ∀ p q, height p=height q → lane p=lane q → Drift.SameClass v p q)
    (hl : ∀ p, 0≤lane p ∧ lane p<d)
    (hh : ∀ i, i<P → L≤height (run a (T+i)).pos ∧ height (run a (T+i)).pos≤L+W)
    (hrow : ∀ i, i<P → (offset104 U T+i)%m=b → (height (run a (T+i)).pos-L)%2=r) :
    share m b*(P/104)≤d*rows W r :=
  h.tariff_sub hr hp hm b height lane hc (fun _ _ _ => hl _) hh hrow

end LangtonsAnt.Ripple.Fibre
