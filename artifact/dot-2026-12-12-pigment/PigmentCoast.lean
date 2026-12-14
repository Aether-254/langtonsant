import PigmentFlag
import PaletteSettles

/-!
# Bounded retreat and the late footprint of a translated tail

All positions on the eventual coast have positive x-coordinate and
lie in a span-ten strip. A nonnegative 104-step displacement bounds
the retreat from any previous coastal position by 104. The transient
and the original support need only a single fixed radius.
-/
namespace LangtonsAnt.Pigment
open Palette
set_option maxHeartbeats 0

variable {s t : FiniteState} {T n : Nat} {B : Int}

structure Coast (s : State) (B : Int) (T : Nat) : Prop where
  height : ∀ i≥T, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+10
  positive : ∀ i≥T, 1≤(run s i).pos.1
  advance : ∀ i≥T, (run s i).pos.1≤(run s (i+104)).pos.1
  east : ∀ X : Int, ∃ N, ∀ i≥N, X<(run s i).pos.1

private theorem move_bound (u : State) (i d : Nat) :
    (run u i).pos.1≤(run u (i+d)).pos.1+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have mv : (run u (i+d)).pos.1≤(run u (i+d+1)).pos.1+1 := by
      change _≤(move (run u (i+d)).pos (run u (i+d+1)).dir).1+1
      cases (run u (i+d+1)).dir <;> simp [move] <;> omega
    rw [←Nat.add_assoc]
    omega

theorem Coast.retreat {u : State} (g : Coast u B T)
    {i : Nat} (hi : T≤i) (le : i≤n) :
    (run u i).pos.1≤(run u n).pos.1+104 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases far : i+104≤n
    · have h := ih (n-104) (by omega) (by omega)
      have k := g.advance (n-104) (by omega)
      rw [show n-104+104=n by omega] at k
      omega
    have h := move_bound u i (n-i)
    rw [show i+(n-i)=n by omega] at h
    omega

def Trace (t : FiniteState) (B : Int) (C : Nat) : Prop :=
  ∀ p∈t.black, norm p≤C ∨
    (1≤p.1 ∧ p.1≤t.pos.1+104 ∧ B≤weight p ∧ weight p≤B+10)

theorem Coast.trace (g : Coast s.toState B T) :
    ∃ C : Nat, ∀ n≥T, ∀ t : FiniteState, run s.toState n=t.toState → Trace t B C := by
  let past := s.black++(List.range T).map (fun i => (run s.toState i).pos)
  refine ⟨extent past,?_⟩
  intro n hn t ht p hp
  by_cases touched : ∃ i<n, (run s.toState i).pos=p
  · obtain ⟨i,lt,he⟩ := touched
    by_cases early : i<T
    · left
      exact within (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨i,List.mem_range.mpr early,he⟩)))
    rw [←he]
    have h := g.retreat (show T≤i from by omega) (Nat.le_of_lt lt)
    rw [ht] at h
    exact Or.inr ⟨g.positive i (by omega),h,g.height i (by omega)⟩
  have e := TraceHull.untouched s.toState n p (fun i hi hit => touched ⟨i,hi,hit⟩)
  rw [ht] at e
  have mem : p∈s.black := by simpa [FiniteState.toState,hp] using e.symm
  exact Or.inl (within (List.mem_append.mpr (Or.inl mem)))

theorem extent_coast {C : Nat} (tr : Trace t B C)
    (far : 4*((C:Int)+B.natAbs+200)≤t.pos.1) :
    (extent t.black:Int)≤t.pos.1+B.natAbs+120 := by
  have e : extent t.black ∈ (points (proxy t.black)).map norm := List.max_mem (by simp [points])
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp e
  rcases List.mem_cons.mp hp with first|black
  · rw [first] at eq
    simp [proxy,norm] at eq
    omega
  have h := tr p black
  unfold weight norm at h
  unfold norm at eq
  omega

#print axioms Coast.retreat
#print axioms Coast.trace
#print axioms extent_coast
end LangtonsAnt.Pigment
