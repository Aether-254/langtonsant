import StrideParity

/-!
# The whole paid parity belongs to one locked side after startup
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

open Span

variable {l : List Bool} {v : View} {T d : Nat}

theorem all_east (h : Pattern v T l) (hq : 0<l.length) (ha : atBit l d=true)
    (he : v.facing (T+d+tick (half l.length) (half l.length))=.east)
    (i j : Nat) (hj : j<2*half l.length) :
    let p := half l.length
    let u := launch (T+d) p+tick p i
    newColumn v.s v.a v.b (u+j)=true →
      v.facing (u+j)=.east ∧ v.x (u+j+1)=v.hi (u+j)+1 := by
  have hm : v.front (T+d) := (h d).trans ha
  have hh := tag_side (clock h) (Nat.le_add_right T d) hm (half_pos hq) he i
  exact locked hh.2 hh.1 hj

theorem rails (h : Pattern v T l) (hl : v.Legit) (hq : 0<l.length)
    (ha : atBit l d=true)
    (he : v.facing (T+d+tick (half l.length) (half l.length))=.east) :
    Rail (run v.s (launch (T+d) (half l.length))) (half l.length) (speed l d) := by
  let p := half l.length
  let L := launch (T+d) p
  have hc := clock h
  have hp : 0<p := half_pos hq
  have hd := Nat.le_add_right T d
  have hm : v.front (T+d) := (h d).trans ha
  have hh := tag_side hc hd hm hp he
  constructor
  · intro n
    have hs : Spokes v (T+d) p (p+n) :=
      fun j _ => (Bool.eq_iff_iff.mp (hc.iterate hd j)).mpr hm
    exact hs.posts hp hl he
  intro i
  let u := L+tick p i
  obtain ⟨hx,hw⟩ := hh i
  have hy : v.hi (u+2*p)=v.x (u+2*p) := by
    have hj := (hh (i+1)).1
    rw [tick_succ,←Nat.add_assoc] at hj
    exact hj
  have hf := exact_advance hw hx hy
  have hu : T≤u := by unfold u L launch;omega
  have hg : rise v.s v.a v.b u (2*p)=speed l d :=
    ((hc.axis_clocks (by omega)).1.shift (Nat.le_refl _) hu).trans (charge h he)
  change (run (run v.s L) (tick p (i+1))).pos.1=
      (run (run v.s L) (tick p i)).pos.1+↑(speed l d)
  rw [←run_add,←run_add,tick_succ,←Nat.add_assoc,←hg]
  exact hf

def reset (p a d : Nat) := tick p (limit p a)+(2*p-d-1)

theorem reset_time {p d : Nat} (hd : d<2*p) (T a i : Nat) :
    launch (T+d) p+tick p i+reset p a d=T+2*p*(p+i+limit p a+1) := by
  unfold launch reset tick
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add]
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.all_east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.rails
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.reset_time
