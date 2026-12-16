import SignTraceWall
import SignTraceHighway
import FiniteAnt

/-!
# A computable forced start for finite initial lists

Take a square centered at the head at time T, large enough to
contain every initially black site. It may be skipped altogether
when the initial list is empty.
-/

namespace LangtonsAnt.SignTrace.AffineCheck
open Wall (Within limit)

def radius (o : Point) : List Point → Nat
  | [] => 0
  | p::X => max (max (p.1-o.1).natAbs (p.2-o.2).natAbs) (radius o X)

def cut (f : FiniteState) (T P : Nat) :=
  if f.black=[] then T else limit T P (radius (f.run T).pos f.black)

def Away (f : FiniteState) (U : Nat) :=
  ∀ i, U≤i → (run f.toState i).pos∉f.black

variable {f : FiniteState} {T P U : Nat} {p o : Point} {X : List Point}

theorem contains (h : p∈X) : Within o (radius o X) p := by
  induction X with
  | nil => simp at h
  | cons q X ih =>
    rw [radius]
    rcases List.mem_cons.mp h with rfl|hx
    · unfold Within
      omega
    have := ih hx
    unfold Within at *
    omega

theorem starts (f : FiniteState) (T P : Nat) : T≤cut f T P := by
  unfold cut
  split
  · exact Nat.le_refl _
  unfold limit
  omega

theorem reference (f : FiniteState) : Apart f.toState.board plain f.black false := by
  intro p hp
  simp [plain,FiniteState.toState,hp]

theorem position (f : FiniteState) (i : Nat) :
    (run f.toState i).pos=(f.run i).pos := by
  rw [←FiniteState.toState_run]
  rfl

theorem forced (hp : 0<P) (h : Repeats (signal f.toState.board f.toState) T P) :
    Away f (cut f T P) ∧ ∃ v, HighwayFrom f.toState (cut f T P) P v := by
  rw [cut]
  split
  · rename_i hz
    have hh := reference f
    rw [hz] at hh
    exact ⟨fun _ _ => by simp [hz],Wall.clear_reference hh h⟩
  let r := radius (f.run T).pos f.black
  have hh : ∀ p∈f.black, Within (run f.toState T).pos r p := by
    intro p hx
    rw [position]
    exact contains hx
  obtain ⟨hw,he⟩ := Wall.square_bound (reference f) h hp hh
  exact ⟨fun i hi hx => he i hi (hh _ hx),hw⟩

theorem aligned (h : Away f U) (i : Nat) (hi : U≤i) :
    signal f.toState.board f.toState i=readColor f.toState i := by
  have := outside (reference f) (h i hi)
  simpa only [reads,Bool.xor_false] using this

end LangtonsAnt.SignTrace.AffineCheck
