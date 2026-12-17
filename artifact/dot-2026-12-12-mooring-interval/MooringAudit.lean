import MooringDemand
import MooringVerified

/-!
# A necessary test using six positions and a bound on active ink

Start and end positions plus four independent observations
are sufficient. No heading at either endpoint is required,
nor a promise that the displayed positions are extrema.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {c t : Nat}

def observe (a e w n b z : Point) (N c : Nat) :=
  estimate a.1 e.1 w.1 z.1 N c && estimate a.2 n.2 b.2 z.2 N c

theorem observed (p : i≤N) (q : j≤N) (u : k≤N) (w : t≤N)
    (v : (active s N).length≤c) :
    observe s.pos (run s i).pos (run s j).pos (run s k).pos (run s t).pos
      (run s N).pos N c=true :=
  Bool.and_eq_true_iff.mpr ⟨projected bill p q v,rotated_estimate bill .east u w v⟩

theorem identifies (p : i≤N) (q : j≤N) (u : k≤N) (w : t≤N)
    (h : observe s.pos (run s i).pos (run s j).pos (run s k).pos (run s t).pos
      (run s N).pos N c=false) :
    c<(active s N).length := by
  by_cases e : (active s N).length≤c
  · rw [observed p q u w e] at h; contradiction
  omega

theorem listed {ps : List Point} (a : ∀ p, s.board p=true → p∈ps)
    (p : i≤N) (q : j≤N) (u : k≤N) (w : t≤N) :
    observe s.pos (run s i).pos (run s j).pos (run s k).pos (run s t).pos
      (run s N).pos N ps.length=true := by
  apply observed p q u w
  exact (simple s N).1.length_le_of_subset fun z h => a z (active_iff.mp h).2

theorem oriented_minima (p : i≤N) (q : j≤N) (v : (active s N).length≤c) :
    let r := gain s i
    let l := gain (back s) j
    let f := purse N (x s N-s.pos.1).natAbs
    demand r l f c≤cuts s N r ∧ demand l r f c≤cuts (back s) N l :=
  (margins bill p q v).2

#print axioms observed
#print axioms identifies
#print axioms listed
#print axioms oriented_minima
end LangtonsAnt.Foreland.Mooring
