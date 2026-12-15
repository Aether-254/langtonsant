import TilesCoincide
import TilesSpread
import TilesChoose

/-!
# Exact-weight synchronized inputs

There are binomial(m,C) distinct prefixes from starts of exactly C
marks on a single fixed diagonal half-ray. All these starts occupy
one and the same certified highway chart at a common later time.
-/
namespace LangtonsAnt.Pigment.Tiles
open Ledger
set_option maxHeartbeats 0
variable {m n C : Nat} {p : Point} {xs : List Bool}

def Ray (p : Point) : Prop := p.1≤-66 ∧ p.2=p.1+26 ∧ p.1%2=0

theorem flat (h : p∈cells xs) : p.1=p.2 ∧ p.1%2=0 := by
  induction xs generalizing p with
  | nil => simp [cells] at h
  | cons b xs ih =>
    rcases member.mp h with ⟨_,rfl⟩|r
    · decide
    have a := ih r
    cases b <;> simp [subPoint,jump] at a <;> omega

theorem ray (h : p∈(initial xs).black) : Ray p := by
  refine ⟨left h,?_⟩
  change p∈(cells (pad xs)).map (addPoint origin) at h
  have a := flat (mapped.mp h)
  simp [subPoint,origin] at a
  omega

def synchronized (n m C : Nat) := (fixed m C).map (sample n)

structure Witness (n m C : Nat) (t : List Bool) (f : FiniteState) : Prop where
  distinct : f.black.Nodup
  exact_count : f.black.length=C
  ray : ∀ p∈f.black, Ray p
  pos : f.pos=(0,0)
  dir : f.dir=.north
  tape : Ledger.tape f.toState n=t
  used : Covered f n
  chart : At (run f.toState (latency m C)) (target m C)
  standard : StandardHighwayFrom f.toState (latency m C) (-2,-2)

theorem synchronized_spec (d : Facts) (l : exposed m C≤n) :
    (synchronized n m C).Nodup ∧ (synchronized n m C).length=choose m C ∧
      ∀ t∈synchronized n m C, ∃ f : FiniteState, Witness n m C t f := by
  have u (x : List Bool) (h : x∈fixed m C) : exposed x.length (x.count true)≤n := by
    obtain ⟨a,b⟩ := occurs.mp h
    rwa [a,b]
  refine ⟨lift (free m C) ?_,?_,?_⟩
  · intro x hx y hy e
    exact inject d ((occurs.mp hx).1.trans (occurs.mp hy).1.symm) (u x hx) (u y hy) e
  · rw [synchronized,List.length_map,choose_count]
  intro t h
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,c⟩ := occurs.mp a
  refine ⟨initial x,(markers x).1,(markers x).2.trans c,fun p r => ray r,rfl,rfl,rfl,
    covered d (u x a),?_,?_⟩
  · rw [←b,←c]
    exact finish d x
  rw [←b,←c]
  exact standard d x

#print axioms ray
#print axioms synchronized_spec
end LangtonsAnt.Pigment.Tiles
