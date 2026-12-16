import StrideBounds

/-!
# Fresh leading half-planes survive transcript cropping at every post
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def Fresh (s : State) := ∀ z : Point, s.pos.1≤z.1 → s.board z=false

def blank (f : FiniteState) := f.black.all (fun z => decide (z.1<f.pos.1))

variable {s t : State} {p a : Nat}

theorem blank_iff (f : FiniteState) : blank f=true ↔ Fresh f.toState := by
  simp only [blank,List.all_eq_true,decide_eq_true_eq,Fresh,FiniteState.toState,
    decide_eq_false_iff_not]
  constructor
  · exact fun h z hz hm => Int.not_le.mpr (h z hm) hz
  exact fun h z hz => Int.lt_of_not_ge (fun hm => h z hm hz)

theorem ink_now (hc : Copy s t) (n : Nat) (z : Point) (hz : (run t n).board z=true) :
    (run s n).board (addPoint s.pos z)=true := by
  induction n with
  | zero => exact hc.ink _ hz
  | succ n ih =>
    have hp := hc.pos n
    have hh := hc.color n
    rw [run_succ] at hz ⊢
    change flip (run t n).board (run t n).pos z=true at hz
    change flip (run s n).board (run s n).pos (addPoint s.pos z)=true
    by_cases he : z=(run t n).pos
    · subst z
      rw [←hp,flip,ite_eq_left rfl]
      rw [flip,ite_eq_left rfl] at hz
      unfold readColor at hh
      rwa [hh]
    have hn : addPoint s.pos z≠(run s n).pos := by
      rw [hp]
      intro hv
      simp only [addPoint,Prod.mk.injEq] at hv
      exact he (Prod.ext (by omega) (by omega))
    rw [flip,ite_eq_right he] at hz
    rw [flip,ite_eq_right hn]
    exact ih hz

theorem keep_fresh (hc : Copy s t) {n : Nat} (h : Fresh (run s n)) :
    Fresh (run t n) := by
  intro z hz
  apply Bool.eq_false_iff.mpr
  intro hb
  have he := ink_now hc n z hb
  rw [h _ (by rw [hc.pos];simp only [addPoint];omega)] at he
  contradiction

theorem keep_rail (hc : Copy s t) (h : Rail s p a) : Rail t p a := by
  constructor
  · intro n
    constructor
    · intro i hi
      rw [←hc.dir]
      exact (h.posts n).face i hi
    · intro i hi
      exact keep_fresh hc ((h.posts n).fresh i hi)
    intro i hi
    have hh := (h.posts n).rise i hi
    rw [hc.pos,hc.pos] at hh
    simp only [addPoint] at hh
    omega
  intro i
  have he := h.gain i
  rw [hc.pos,hc.pos] at he
  simp only [addPoint] at he
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.blank_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.ink_now
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.keep_fresh
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.keep_rail
