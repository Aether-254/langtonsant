import ShuttleBody
import ShuttlePlate
import ShuttleFuse

/-!
# A finite family with quadratic, exact, highway onset

We measure size in two ways: the exact number of black cells and
the exact height of their bounding box. Both grow linearly, while
the *first* translated-pose onset over all positive periods, and the
*first* canonical-phase onset, grow quadratically.
-/
namespace LangtonsAnt.Shuttle

def marks (n : Nat) := body n ++ tile (floorY n)

theorem marks_length (n : Nat) : (marks n).length=10*n+49 := by
  rw [marks,List.length_append,body_len,tile_len]

theorem marks_nodup (n : Nat) : (marks n).Nodup := by
  rw [marks,List.nodup_append]
  refine ⟨body_nodup _,tile_nodup _,?_⟩
  intro p hp q hq he
  have h₁ := ((body_mem n p).mp hp).1
  have h₂ := ((tile_mem _ q).mp hq).1
  subst q
  omega

theorem marks_iff (n : Nat) (p : Point) :
    p ∈ marks n ↔ (finish n).board p=true := by
  rw [marks,List.mem_append,body_mem,tile_mem]
  by_cases hy : p.2≤floorY n
  · rw [lower_gate n p hy]
    exact ⟨fun h => h.elim And.right And.right,fun hb => Or.inr ⟨hy,hb⟩⟩
  · exact ⟨fun h => h.elim And.right (fun hh => (hy hh.1).elim),
      fun hb => Or.inl ⟨by omega,hb⟩⟩

theorem finish_finite (n : Nat) : FiniteSupport (finish n).board :=
  ⟨marks n,fun p => (marks_iff n p).mpr⟩

theorem exact_rectangle (n : Nat) :
    (∀ p ∈ marks n, 0 ≤ p.1 ∧ p.1 ≤ 7 ∧ -(2*(n:Int)+11) ≤ p.2 ∧ p.2 ≤ 2*(n:Int)+4) ∧
    (3,-(2*(n:Int)+11)) ∈ marks n ∧ (0,2*(n:Int)+4) ∈ marks n ∧
    (7,-(2*(n:Int)+7)) ∈ marks n := by
  obtain ⟨hb,_,hr⟩ := tile_extremes (floorY n)
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · have hh := body_coords n p h
      rw [floor_eq] at hh
      omega
    · have hh := tile_box (floorY n) p h
      rw [floor_eq] at hh
      omega
  · rw [show -(2*(n:Int)+11)=floorY n-6 by rw [floor_eq];omega]
    exact List.mem_append.mpr (Or.inr hb)
  · exact List.mem_append.mpr (Or.inl (top_mark n))
  · rw [show -(2*(n:Int)+7)=floorY n-2 by rw [floor_eq];omega]
    exact List.mem_append.mpr (Or.inr hr)

def physicalStart (n : Nat) := 8*n*n + 60*n + 41
def standardStart (n : Nat) := 8*n*n + 60*n + 66
def diameter (n : Nat) := 4*n+15

theorem clocks (n : Nat) :
    2*physicalStart n+143 = diameter n * diameter n ∧
    2*standardStart n+93 = diameter n * diameter n ∧
    standardStart n = physicalStart n + 25 := by
  have hm : 4*n*(4*n)=2*(8*n*n) := by
    calc
      4*n*(4*n)=(4*4)*n*n := by ac_rfl
      _=(2*8)*n*n := rfl
      _=2*(8*n*n) := by ac_rfl
  have h₁ : 15*(4*n)=60*n := (Nat.mul_assoc 15 4 n).symm
  have h₂ : 4*n*15=60*n := by rw [Nat.mul_comm (4*n) 15,h₁]
  have hs : diameter n * diameter n = 2*(8*n*n)+120*n+225 := by
    unfold diameter
    rw [Nat.mul_add,Nat.add_mul,Nat.add_mul,hm,h₁,h₂]
    omega
  refine ⟨?_,?_,?_⟩
  · rw [hs]
    unfold physicalStart
    omega
  · rw [hs]
    unfold standardStart
    omega
  · unfold physicalStart standardStart
    omega

theorem first_physical (n : Nat) :
    HighwayFrom (finish n) (physicalStart n) 104 (-2,-2) ∧
    ∀ T Q, 0<Q → ∀ v, HighwayFrom (finish n) T Q v → physicalStart n ≤ T := by
  rw [show physicalStart n=splitTime n+1 by unfold physicalStart splitTime epoch;omega]
  exact ⟨(enters n).physical,fun _ _ hq _ h => (enters n).earliest hq h⟩

theorem first_standard (n : Nat) :
    StandardHighwayFrom (finish n) (standardStart n) (-2,-2) ∧
    ∀ T v, StandardHighwayFrom (finish n) T v → standardStart n ≤ T := by
  rw [show standardStart n=splitTime n+26 by unfold standardStart splitTime epoch;omega]
  exact ⟨(enters n).canonical,fun _ _ h => (enters n).first_canonical h⟩

/-- Unbundled arithmetic is available in `clocks`; all starts,
periods, drifts and boards are the original project definitions. -/
theorem quadratic (n : Nat) :
    (marks n).Nodup ∧ (marks n).length=10*n+49 ∧
    (∀ p, p ∈ marks n ↔ (finish n).board p=true) ∧
    FiniteSupport (finish n).board ∧
    HighwayFrom (finish n) (8*n*n+60*n+41) 104 (-2,-2) ∧
    (∀ T Q, 0<Q → ∀ v, HighwayFrom (finish n) T Q v → 8*n*n+60*n+41 ≤ T) ∧
    StandardHighwayFrom (finish n) (8*n*n+60*n+66) (-2,-2) ∧
    (∀ T v, StandardHighwayFrom (finish n) T v → 8*n*n+60*n+66 ≤ T) :=
  ⟨marks_nodup n,marks_length n,marks_iff n,finish_finite n,
    (first_physical n).1,(first_physical n).2,first_standard n⟩

end LangtonsAnt.Shuttle
