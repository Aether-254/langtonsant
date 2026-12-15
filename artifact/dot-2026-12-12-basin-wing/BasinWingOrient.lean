import BasinWingCross

/-!
# Maximum-distance bound between any two recorded head positions

The endpoints can be given in either order. The cost may be met
using any covers of the full window's queried and initially black
sites; no subwindow colors or visits are used as a surrogate.
-/
namespace LangtonsAnt.Basin.Wing
open Tier Spray

def apart (s : State) (i j : Nat) := peak (subPoint (run s j).pos (run s i).pos)

variable {s : State} {N i j R a b : Nat} {L D : List Point}

theorem symmetry (s : State) (i j : Nat) : apart s i j=apart s j i := by
  unfold apart peak subPoint
  dsimp only
  omega

theorem orient (s : State) (i j : Nat) :
    ∃ r, (run (rotateState r s) j).pos.1-(run (rotateState r s) i).pos.1=(apart s i j:Int) := by
  obtain ⟨r,hr⟩ := align (subPoint (run s j).pos (run s i).pos)
  refine ⟨r,?_⟩
  rw [rotate_run,rotate_run,apart,←hr]
  cases r <;> simp only [rotateState,rotatePoint,subPoint] <;> omega

theorem orient_cover (r : Direction) (hL : Covers s N L) :
    Covers (rotateState r s) N (L.map (rotatePoint r)) := by
  intro i hi
  rw [rotate_run]
  exact List.mem_map.mpr ⟨_,hL i hi,rfl⟩

theorem orient_drawn (r : Direction) (hD : Drawn s N D) :
    Drawn (rotateState r s) N (D.map (rotatePoint r)) := by
  intro i hi hc
  rw [rotate_run] at hc ⊢
  have he : s.board (run s i).pos=true := by
    simpa only [rotateState,rotatePoint_inverse] using hc
  exact List.mem_map.mpr ⟨_,hD i hi he,rfl⟩

theorem Charge.ordered (h : Charge R) (hb : 4≤b)
    (price : ∀ d, a*d≤wing d R+b) (hL : Covers s N L) (hD : Drawn s N D)
    (hi : i≤j) (hj : j≤N) :
    a*apart s i j≤L.length+(7+R*9)*D.length+(2*b-4) := by
  obtain ⟨r,hr⟩ := orient s i j
  have hh := h.along hb price (orient_cover r hL) (shade (orient_drawn r hD)) hi hj
  rw [hr,Int.toNat_natCast,List.length_map,List.length_map] at hh
  exact hh

theorem Charge.covers (h : Charge R) (hb : 4≤b)
    (price : ∀ d, a*d≤wing d R+b) (hL : Covers s N L) (hD : Drawn s N D)
    (hi : i≤N) (hj : j≤N) :
    a*apart s i j≤L.length+(7+R*9)*D.length+(2*b-4) := by
  rcases Nat.le_total i j with hm|hm
  · exact h.ordered hb price hL hD hm hj
  rw [symmetry]
  exact h.ordered hb price hL hD hm hi

theorem covers (hL : Covers s N L) (hD : Drawn s N D) (hi : i≤N) (hj : j≤N) :
    6*apart s i j≤L.length+16*D.length+32 :=
  six_charge.covers (a:=6) (b:=18) (by decide) (fun d => by unfold wing;omega) hL hD hi hj

end LangtonsAnt.Basin.Wing
