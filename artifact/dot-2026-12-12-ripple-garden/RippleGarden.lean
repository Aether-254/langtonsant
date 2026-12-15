import RippleExact
import StandardHighway

/-!
# A phase of the standard highway with a cheap opposite key

Use the pose eight steps into highwaySeed, normalized to the origin
facing north. The first 86 queries fit 15 charged and 18 uncharged
sites. Each additional 104 steps fits 22 more uncharged sites.
-/
namespace LangtonsAnt.Ripple.Garden

def black : List Point := [(-1,1),(-1,2),(-2,-1),(-2,0),(-2,1),(-2,3),(-3,-1),(-3,1),(-3,2),(-3,3),(-3,4),(-4,0),(-4,1),(0,0),(1,0)]
def white : List Point := [(-1,0),(-1,3),(-1,4),(-1,5),(-1,6),(-2,2),(-2,4),(-2,5),(-2,6),(-3,0),(-3,5),(0,1),(0,2),(0,3),(0,4),(0,5),(1,3),(1,4)]
def fringe : List Point := [(-1,7),(0,6),(0,7),(0,8),(1,1),(1,2),(1,5),(1,6),(1,7),(1,8),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(3,1),(3,2),(3,5),(3,6)]
def shoot (p : Point) : Point := (p.1+2,p.2+2)

def raw := highwaySeed.run 8
def stem := normalize .south (-2,-2) raw.toState
def F := LangtonsAnt.flip stem.board heel

set_option maxRecDepth 4000

theorem stem_pos : stem.pos=(0,0) := by decide +kernel
theorem stem_dir : stem.dir=.north := by decide +kernel

theorem stem_highway : HighwayFrom stem 0 104 (2,2) := by
  have h : HighwayFrom raw.toState 0 104 (-2,-2) := by
    rw [raw,FiniteState.toState_run]
    intro n _
    rw [←run_add,←run_add,←Nat.add_assoc]
    exact highwaySeed_highway (8+n) (Nat.zero_le _)
  exact (h.translate (negPoint (-2,-2))).rotate .south

theorem stem_read (i : Nat) : readColor stem i=certifiedColor (8+i) := by
  rw [stem,normalize_readColor,raw,FiniteState.toState_run,←highwaySeed_exact_reads]
  unfold readColor
  rw [run_add]

theorem charges : black.all F=true ∧ white.all (fun p => !(F p))=true := by
  decide +kernel

theorem empty_above {p : Point} (h : 2≤weight p) : F p=false := by
  have he : p≠heel := by
    intro e; rw [e] at h; exact absurd h (by decide)
  have hb : raw.black.all (fun q => decide (-5 ≤ weight q)) = true := by decide +kernel
  rw [F,flip_other _ he]
  change decide (subPoint (rotatePoint .south p) (negPoint (-2,-2)) ∈ raw.black)=false
  have hn : subPoint (rotatePoint .south p) (negPoint (-2,-2)) ∉ raw.black := by
    intro hh
    have ht := of_decide_eq_true (List.all_eq_true.mp hb _ hh)
    simp only [weight,subPoint,rotatePoint,negPoint] at h ht
    omega
  simp [hn]

theorem fringe_high : fringe.all (fun p => decide (2≤weight p))=true := by decide +kernel

theorem shoot_base : (black++white).all
    (fun p => decide (shoot p ∈ (black++white)++fringe))=true := by decide +kernel

end LangtonsAnt.Ripple.Garden
