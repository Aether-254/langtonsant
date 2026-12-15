import BasinLoans
import BasinGrowth

/-!
# Seven discoveries on average per full drift column

The next-column implication is established at the very same finite
time and the very same fresh frontier as the six-height alternative.
For the cyclic application both columns are sampled beyond the
rank-zero gate. The last residue's successor is residue zero.
-/
namespace LangtonsAnt.Basin
open Ripple.Fibre

variable {s : State} {N T P K k : Nat} {X c : Int} {v : Point} {L : List Point}

theorem Ribbon.Checked.east (tab : Ribbon.Checked) (hs : s.pos.1<X)
    (hc : Clear s X) (n : Nat) (he : X+8+n≤(run s N).pos.1) (hL : Covers s N L) :
    7*n≤L.length := by
  apply advance L X n
  intro z hz hz'
  exact tab.near (by omega) (fun p hp => hc p (by omega)) (by omega) hL

theorem Ribbon.Checked.footprint (tab : Ribbon.Checked) (hs : s.pos.1<X)
    (hc : Clear s X) (hL : Covers s N L) :
    7*((run s N).pos.1-X-8).toNat≤L.length := by
  by_cases h : (run s N).pos.1<X+8
  · omega
  exact tab.east hs hc _ (by omega) hL

theorem Many.column_label (hy : Many s N X k)
    (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X) :
    k≤bill (labels s P v) (X%v.1) := by
  obtain ⟨ys,hn,hl,hh⟩ := hy
  have heq : (ys.map fun y => v.1*y-v.2*X).length=k := by rw [List.length_map,hl]
  rw [←heq]
  apply at_least _ _ (distinct hv X ys hn)
  intro a ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  exact first_at h hp hg (hh _ hy)

theorem step_mod (hp : 0<v.1) (hc : X%v.1=c) :
    (X+1)%v.1=(if c+1=v.1 then 0 else c+1) := by
  have h0 := Int.emod_nonneg X (by omega : v.1≠0)
  have h1 := Int.emod_lt_of_pos X hp
  rw [←Int.emod_add_emod X v.1 1,hc]
  split
  · rename_i h;rw [h,Int.emod_self]
  · exact Int.emod_eq_of_lt (by omega) (by omega)

theorem Ribbon.Checked.residue (tab : Ribbon.Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hc : 0≤c) (hc' : c<v.1) :
    6≤bill (labels s P v) c ∧ (7≤bill (labels s P v) c ∨
      8≤bill (labels s P v) (if c+1=v.1 then 0 else c+1)) := by
  obtain ⟨A,ha,hw⟩ := DiagonalStrip.fresh_east_cut hf
  obtain ⟨X,hx,hm⟩ := select (A+(2*P*P:Nat)) hv hc hc'
  let n := (X+9-s.pos.1).toNat
  have hs : s.pos.1<X := by omega
  have hb : Clear s X := fun p hp => hw p (by omega)
  have he : X+9≤(run s (P*n)).pos.1 := by
    have := step_bound h hv n
    unfold n at *
    omega
  have hg (i : Nat) (hi : i<2*P*P) : (run s i).pos.1<X := by
    have := prefix_bound s i
    omega
  constructor
  · rw [←hm]
    exact Many.column_label (six hs hb he) h hp hv hg
  rcases tab.ladder hs hb he with hl|hr
  · left
    rw [←hm]
    exact hl.column_label h hp hv hg
  · right
    rw [←step_mod hv hm]
    exact hr.column_label h hp hv (fun i hi => Int.lt_trans (hg i hi) (by omega))

theorem Ribbon.Checked.cycle (tab : Ribbon.Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1) :
    7*v.1.natAbs≤(rankZeroReps P (readColor s)).length := by
  have hh : 7*v.1.natAbs≤(labels s P v).length := by
    apply circular
    intro z hz hz'
    rw [show (v.1.natAbs:Int)=v.1 by omega]
    exact tab.residue hf h hp hv hz (by omega)
  simpa only [labels,List.length_map] using hh

theorem Ribbon.Checked.floor (tab : Ribbon.Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P v) (hp : 0<P) :
    7*peak v≤(rankZeroReps P (readColor (run s T))).length := by
  obtain ⟨r,hr⟩ := align v
  by_cases hzero : peak v=0
  · simp [hzero]
  have hh := tab.cycle (finiteSupport_rotate (finiteSupport_run s hf T) r)
    ((onset h).rotate r) hp (by omega)
  rw [hr,show readColor (rotateState r (run s T))=readColor (run s T) from
    funext (rotate_readColor r (run s T))] at hh
  simpa using hh

theorem Ribbon.Checked.rate (tab : Ribbon.Checked) (hf : FiniteSupport s.board)
    (h : HighwayFrom s T P v) (hp : 0<P) (hg : Grows (volume s) P K) :
    7*peak v≤K := by
  rw [←(occupied h hp).mp hg]
  exact tab.floor hf h hp

end LangtonsAnt.Basin
