import MooringPlan

/-!
# Read the exact split from the original board

Only initial black contacts before N contribute. Every
knot of the scan is such a contact, and all open gaps
remain valid under a first-arrival restart.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def occupied (s : State) (N : Nat) := (active s N).map Prod.fst

theorem occupied_iff :
    U∈occupied s N ↔ ∃ t<N, s.board (run s t).pos=true ∧ x s t=U := by
  constructor
  · intro v
    obtain ⟨p,h,e⟩ := List.mem_map.mp v
    obtain ⟨⟨t,l,rfl⟩,z⟩ := active_iff.mp h
    exact ⟨t,l,z,e⟩
  rintro ⟨t,l,z,e⟩
  exact List.mem_map.mpr ⟨_,active_iff.mpr ⟨⟨t,l,rfl⟩,z⟩,e⟩

theorem unit (s : State) (N : Nat) (U : Int) : Clear s N U (U+1) := by
  intro t l z h y;omega

theorem Chain.extend {ds : List Nat} (v : Chain s N (U+1) ds)
    (h : U+1∉occupied s N) : Chain s N U (extend ds) := by
  cases ds with
  | nil => exact ⟨by decide,unit _ _ _,trivial⟩
  | cons n ds =>
    rw [Chain] at v
    rw [Mooring.extend,Chain,show U+((n+1:Nat):Int)=U+1+n by omega]
    refine ⟨Nat.succ_pos _,?_,v.2.2⟩
    intro t l z m p
    by_cases y : x s t=U+1
    · exact h (occupied_iff.mpr ⟨t,l,z,y⟩)
    exact v.2.1 t l z (by omega) p

theorem scanned (s : State) (N n : Nat) (U : Int) :
    Chain s N U (plan (occupied s N) U n) := by
  induction n generalizing U with
  | zero => trivial
  | succ n ih =>
    rw [plan]
    split
    · exact ⟨by decide,unit _ _ _,ih (U+1)⟩
    exact (ih _).extend (by assumption)

def gaps (s : State) (N r : Nat) := plan (occupied s N) s.pos.1 r

theorem lateral {r : Nat} :
    U∈knots s.pos.1 (gaps s N r) ↔
    (∃ p∈active s N, p.1=U) ∧ s.pos.1<U ∧ U<s.pos.1+r := by
  rw [gaps,plan_iff,occupied,List.mem_map]

#print axioms occupied_iff
#print axioms unit
#print axioms Chain.extend
#print axioms scanned
#print axioms lateral
end LangtonsAnt.Foreland.Mooring
