import PaletteSnapshot
import EntranceChecker

/-!
# A current-snapshot radius that diverges along every finite orbit

Include the current head among the listed black cells. As soon as
either endpoint has smaller radius than a prior excursion, the other
endpoint must account for the excursion, by the trace-hull theorem.
-/
namespace LangtonsAnt.Palette
open TraceHull
set_option maxHeartbeats 0

def points (s : FiniteState) := s.pos::s.black
def norm (p : Point) : Nat := max p.1.natAbs p.2.natAbs
def radius (s : FiniteState) : Nat := ((points s).map norm).max (by simp [points])
def tip (s : FiniteState) : Int := ((points s).map Prod.fst).max (by simp [points])

variable {s t : FiniteState} {R : Nat} {p : Point}

theorem norm_le (h : p∈points s) : norm p≤radius s :=
  List.le_max_of_mem (List.mem_map.mpr ⟨p,h,rfl⟩)

theorem tip_le (h : p∈points s) : p.1≤tip s :=
  List.le_max_of_mem (List.mem_map.mpr ⟨p,h,rfl⟩)

theorem tip_attained (s : FiniteState) : ∃ p∈points s, p.1=tip s :=
  List.mem_map.mp (List.max_mem (by simp [points]))

theorem radius_le (h : ∀ p∈points s, norm p≤R) : radius s≤R := by
  have e : radius s ∈ (points s).map norm := List.max_mem _
  obtain ⟨p,hp,w⟩ := List.mem_map.mp e
  rw [←w]
  exact h p hp

theorem norm_rotate (r : Direction) (p : Point) : norm (rotatePoint r p)=norm p := by
  cases r <;> simp [norm,rotatePoint] <;> omega

theorem radius_rotate (r : Direction) (s : FiniteState) : radius (s.rotate r)=radius s := by
  have eq : (points (s.rotate r)).map norm=(points s).map norm := by
    have e : norm ∘ rotatePoint r=norm := funext (norm_rotate r)
    simp [points,FiniteState.rotate,List.map_map,e,norm_rotate]
  have a : radius (s.rotate r) ∈ (points (s.rotate r)).map norm := List.max_mem _
  have b : radius s ∈ (points s).map norm := List.max_mem _
  rw [eq] at a
  rw [←eq] at b
  exact Nat.le_antisymm (List.le_max_of_mem a) (List.le_max_of_mem b)

theorem inside {N i : Nat} (hs : radius s≤R) (ht : radius (s.run N)≤R) (hi : i≤N) :
    norm (run s.toState i).pos≤R := by
  have source (p : Point) (hp : p∈points s) := Nat.le_trans (norm_le hp) hs
  have dest (p : Point) (hp : p∈points (s.run N)) := Nat.le_trans (norm_le hp) ht
  have bound (a b : Int) (good : ∀ p, norm p≤R → score a b p≤R) :
      score a b (run s.toState i).pos≤R := by
    apply (half_plane_iff s.toState N a b R).mpr _ i hi
    rw [←s.toState_run]
    refine ⟨good _ (source s.pos (by simp [points])),
      good _ (dest (s.run N).pos (by simp [points])),?_⟩
    intro p he
    apply good
    by_cases h : p∈s.black
    · exact source p (List.mem_cons_of_mem _ h)
    by_cases k : p∈(s.run N).black
    · exact dest p (List.mem_cons_of_mem _ k)
    simp [FiniteState.toState,h,k] at he
  have x := bound 1 0 (by intro p h; simp only [score,norm] at h ⊢;omega)
  have x' := bound (-1) 0 (by intro p h; simp only [score,norm] at h ⊢;omega)
  have y := bound 0 1 (by intro p h; simp only [score,norm] at h ⊢;omega)
  have y' := bound 0 (-1) (by intro p h; simp only [score,norm] at h ⊢;omega)
  unfold score at x x' y y'
  unfold norm
  omega

private theorem exits (s : State) (R : Nat) :
    ∃ n, R<norm (run s n).pos := by
  let axis := (List.range (2*R+1)).map fun i : Nat => (i:Int)-R
  let square := axis.flatMap fun a => axis.map fun b => (a,b)
  obtain ⟨n,hn⟩ := escapes_finite_set s square
  refine ⟨n,?_⟩
  by_cases small : norm (run s n).pos≤R
  · apply False.elim
    apply hn
    unfold norm at small
    have mem (a : Int) (h : a.natAbs≤R) : a∈axis := by
      exact List.mem_map.mpr ⟨(a+R).toNat,List.mem_range.mpr (by omega),by omega⟩
    exact List.mem_flatMap.mpr ⟨(run s n).pos.1,mem _ (by omega),
      List.mem_map.mpr ⟨(run s n).pos.2,mem _ (by omega),rfl⟩⟩
  omega

theorem radius_grows (s : FiniteState) (R : Nat) :
    ∃ i, ∀ n≥i, R<radius (s.run n) := by
  obtain ⟨i,far⟩ := exits s.toState (max R (radius s))
  refine ⟨i,?_⟩
  intro n hn
  by_cases h : radius (s.run n)≤R
  · have bound := inside (s:=s) (R:=max R (radius s)) (by omega) (N:=n) (by omega) hn
    omega
  omega

#print axioms radius_rotate
#print axioms inside
#print axioms radius_grows
end LangtonsAnt.Palette
