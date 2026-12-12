import ShapeSamples

/-! The finite predicate uses just the oriented read-word trace. It
never runs a prescribed infinite board or trusts a simulation. -/

namespace LangtonsAnt.Oblique.Test
open DiagonalStrip

variable {s : State} {bits : List Bool} {v : Point} {d : Direction} {g : Shape}

def track (d : Direction) (bits : List Bool) (i : Nat) :=
  rotatePoint d (wordPos (cyclicBits bits) i)

def vector (d : Direction) (bits : List Bool) := track d bits bits.length

def geometry (g : Shape) (d : Direction) (bits : List Bool) : Bool :=
  let r := List.range bits.length
  let v := vector d bits
  g.allowed v && r.all (fun i => r.all (fun j => r.all (fun k =>
    g.pair (offset (subPoint (track d bits j) (track d bits i)) v k))))

theorem normal_pose (s : State) :
    (normalize s.dir s.pos s).pos = (0,0) ∧ (normalize s.dir s.pos s).dir = .north := by
  constructor
  · change rotatePoint (inverseRotation s.dir) (addPoint (negPoint s.pos) s.pos) = _
    have he : addPoint (negPoint s.pos) s.pos = (0,0) :=
      Prod.ext (by simp [addPoint,negPoint]; omega) (by simp [addPoint,negPoint]; omega)
    rw [he,rotatePoint_zero]
  · change rotateDir (inverseRotation s.dir) s.dir = _
    simpa only [rotateDir_north] using rotateDir_inverse s.dir .north

theorem track_eq (hr : ∀ n, readColor s n = cyclicBits bits n) (i : Nat) :
    (run s i).pos = addPoint s.pos (track s.dir bits i) := by
  let u := normalize s.dir s.pos s
  have hw : readColor u = cyclicBits bits := by
    funext n
    exact (normalize_readColor _ _ _ _).trans (hr n)
  have hh := normal_pose s
  have he : pose s.dir s.pos (run u i) = run s i := by
    unfold u
    rw [normalize_run, pose_normalize]
  unfold track
  rw [← hw, wordPos_reads (s := u) hh.1 hh.2]
  exact congrArg State.pos he.symm

theorem track_delta (hr : ∀ n, readColor s n = cyclicBits bits n) (i j : Nat) :
    subPoint (track s.dir bits j) (track s.dir bits i) = delta s i j := by
  rw [delta,track_eq hr,track_eq hr]
  apply Prod.ext <;> simp [subPoint, addPoint] <;> omega

theorem vector_eq (hr : ∀ n, readColor s n = cyclicBits bits n)
    (hh : HighwayFrom s 0 bits.length v) : vector s.dir bits = v := by
  have he := (hh 0 (by omega)).1
  rw [Nat.zero_add, run_zero, track_eq hr] at he
  change addPoint _ (vector s.dir bits) = addPoint _ v at he
  exact (subPoint_addPoint s.pos _).symm.trans
    ((congrArg (fun p => subPoint p s.pos) he).trans (subPoint_addPoint s.pos _))

theorem geometry_spec (hr : ∀ n, readColor s n = cyclicBits bits n)
    (hh : HighwayFrom s 0 bits.length v) (hp : 0 < bits.length) :
    geometry g s.dir bits = true ↔ g.allowed v = true ∧ Fits g s := by
  simp only [geometry, vector_eq hr hh, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    track_delta hr]
  constructor
  · rintro ⟨hv,hs⟩
    exact ⟨hv, Samples.fits hs hp hh hv⟩
  · rintro ⟨hv,hs⟩
    exact ⟨hv, hs.samples hh⟩

/-- Realize a consistent word in any prescribed starting direction. -/
theorem oriented_realization (hp : 0 < bits.length)
    (hc : ConsistentWord bits.length (cyclicBits bits)) (d : Direction) :
    ∃ s : State, ∃ v : Point, FiniteSupport s.board ∧ s.dir = d ∧
      HighwayFrom s 0 bits.length v ∧ ∀ n, readColor s n = cyclicBits bits n := by
  let u := wordRealization bits.length (cyclicBits bits)
  let a := normalize u.dir u.pos u
  have hf : FiniteSupport u.board := wordRealization_finite _ _
  have hh : HighwayFrom u 0 bits.length (wordDrift bits.length (cyclicBits bits)) :=
    hc.realization_highway hp
  have ht := ((hh.translate (negPoint u.pos)).rotate (inverseRotation u.dir)).rotate d
  refine ⟨rotateState d a,_,finiteSupport_rotate (finiteSupport_normalize hf u.dir u.pos) d,
    ?_,ht,?_⟩
  · change rotateDir d (normalize u.dir u.pos u).dir = d
    rw [(normal_pose u).2,rotateDir_north]
  · intro n
    rw [rotate_readColor, show readColor a n = readColor u n from normalize_readColor _ _ _ _]
    unfold u
    rw [hc.realization_reads hp]
    simp [cyclicBits]

end LangtonsAnt.Oblique.Test
