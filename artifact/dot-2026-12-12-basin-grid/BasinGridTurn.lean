import BasinGridPlane

/-! Rotation, a direction of escape and the standard tail obstruction. -/
namespace LangtonsAnt.Basin.Grid

def Close (p q : Point) : Prop :=
  (p.1=q.1 → (q.2-p.2).natAbs≤7) ∧ (p.2=q.2 → (q.1-p.1).natAbs≤7)

variable {s : State} {x y z : Int}

theorem Narrow.pair (h : Narrow s) (i j : Nat) :
    Close (run s i).pos (run s j).pos := by
  have hi : Seen s (run s i).pos.1 (run s i).pos.2 := ⟨i,rfl⟩
  have hj : Seen s (run s j).pos.1 (run s j).pos.2 := ⟨j,rfl⟩
  constructor
  · intro he
    rw [←he] at hj
    have := h.vertical hi hj
    have := h.vertical hj hi
    omega
  · intro he
    rw [←he] at hj
    have := h.horizontal hi hj
    have := h.horizontal hj hi
    omega

theorem Close.turn {p q : Point} (h : Close p q) (r : Direction) (v : Point) :
    Close (rotatePoint r (addPoint v p)) (rotatePoint r (addPoint v q)) := by
  unfold Close at *
  cases r <;> simp only [rotatePoint,addPoint] <;> omega

theorem Narrow.rotate (h : Narrow s) (r : Direction) : Narrow (rotateState r s) := by
  have hp (i j) : Close (run (rotateState r s) i).pos (run (rotateState r s) j).pos := by
    rw [rotate_run,rotate_run]
    simpa [rotateState,addPoint] using (h.pair i j).turn r (0,0)
  constructor
  · rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
    have := hp i j
    rw [hi,hj] at this
    have h' : (z-y).natAbs≤7 := this.1 rfl
    omega
  · rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
    have := hp i j
    rw [hi,hj] at this
    have h' : (z-y).natAbs≤7 := this.2 rfl
    omega

theorem facing (s : State) : ∃ r, East (rotateState r s) := by
  apply Classical.byContradiction
  intro hn
  have bound (r : Direction) : ∃ b : Int, ∀ i, (rotatePoint r (run s i).pos).1<b := by
    have hh : ¬East (rotateState r s) := fun h => hn ⟨r,h⟩
    simp only [East,Classical.not_forall,not_exists,rotate_run,Int.not_le] at hh
    exact hh
  obtain ⟨E,hE⟩ := bound .north
  obtain ⟨W,hW⟩ := bound .south
  obtain ⟨S,hS⟩ := bound .west
  obtain ⟨N,hN⟩ := bound .east
  let cells := (List.range (E+W).toNat).flatMap fun (i:Nat) =>
    (List.range (N+S).toNat).map fun (j:Nat) => ((i:Int)-W,(j:Int)-S)
  obtain ⟨t,ht⟩ := escapes_finite_set s cells
  have he := hE t
  have hw := hW t
  have hs := hS t
  have hν := hN t
  simp only [rotatePoint] at he hw hs hν
  apply ht
  exact List.mem_flatMap.mpr ⟨((run s t).pos.1+W).toNat,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨((run s t).pos.2+S).toNat,List.mem_range.mpr (by omega),
      Prod.ext (by dsimp;omega) (by dsimp;omega)⟩⟩

set_option maxRecDepth 3000 in
theorem standard_offset : wordPos certifiedColor 48=(0,-8) := by
  rw [←show Ripple.Garden.coded=certifiedColor from funext Ripple.Garden.code_eq]
  decide +kernel

theorem Narrow.nonstandard (h : Narrow s) (hs : EventuallyStandard s) : False := by
  obtain ⟨t,_,_,_,hr⟩ := hs
  have hc : readColor (run s t)=certifiedColor := by
    funext i
    rw [←standardColor_eq_certifiedColor,←hr]
    simp only [readColor,run_add]
  have hh := (h.pair t (t+48)).turn (inverseRotation (run s t).dir) (negPoint (run s t).pos)
  rw [run_add,←Ripple.Fibre.canonical_coordinate,hc,standard_offset] at hh
  have hz : addPoint (negPoint (run s t).pos) (run s t).pos=(0,0) := by simp [addPoint,negPoint];omega
  rw [hz,rotatePoint_zero] at hh
  have : ((-8:Int)-0).natAbs≤7 := hh.1 rfl
  omega

end LangtonsAnt.Basin.Grid
