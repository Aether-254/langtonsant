import BasinTierEndpoint
import BasinSprayQuotient

/-!
# The three credit schedules on the translating quotient

For east displacement d>0 a black discovery class spoils at most
min(w,d) column residues at width w. Different widths are charged
with their individual multiplicities, not all at the worst width.
-/
namespace LangtonsAnt.Basin.Tier
open Spray Ripple.Fibre

def weight (d R : Nat) := min 1 d+2*min 3 d+R*min 9 d

def tickets (D : List Point) (v : Point) (w : Nat) := D.flatMap fun p =>
  (List.range (min w v.1.natAbs)).map fun j : Nat => ((p.1-j)%v.1,p.2)

def assets (s : State) (P : Nat) (v : Point) (R : Nat) :=
  let f := tickets (stains s P v) v
  labels s P v ++ f 1 ++ copies (f 3) 2 ++ copies (f 9) R

variable {s : State} {P T N w : Nat} {X c : Int} {v p : Point} {D : List Point}

theorem issue (D : List Point) (v : Point) (w : Nat) :
    (tickets D v w).length=min w v.1.natAbs*D.length := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    unfold tickets at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem assets_length (s : State) (P R : Nat) (v : Point) :
    (assets s P v R).length=(rankZeroReps P (readColor s)).length+
      weight v.1.natAbs R*(dark P (readColor s)).length := by
  simp only [assets,weight,List.length_append,copies_size,issue,labels,List.length_map,stains,
    Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem assets_bill (s : State) (P R : Nat) (v : Point) (c : Int) :
    bill (assets s P v R) c=bill (labels s P v) c+
      bill (tickets (stains s P v) v 1) c+2*bill (tickets (stains s P v) v 3) c+
      R*bill (tickets (stains s P v) v 9) c := by
  simp only [assets,bill_append,copies_bill]

theorem credit (hv : 0<v.1) (hx : X≤p.1) (hx' : p.1<X+w)
    (hd : phaseLabel v p∈D) : 1≤bill (tickets D v w) (X%v.1) := by
  let j := ((p.1-X)%v.1).toNat
  have hl := Int.emod_nonneg (p.1-X) (by omega : v.1≠0)
  have hu := Int.emod_lt_of_pos (p.1-X) hv
  have hj : j<min w v.1.natAbs := by
    unfold j
    by_cases hh : p.1-X<v.1
    · rw [Int.emod_eq_of_lt (by omega) hh];omega
    · omega
  have he : ((phaseLabel v p).1-j)%v.1=X%v.1 := by
    simp only [phaseLabel,j,Int.toNat_of_nonneg hl]
    rw [Int.emod_sub_emod,Int.sub_emod_emod,show p.1-(p.1-X)=X by omega]
  apply at_least (L:=tickets D v w) _ [(phaseLabel v p).2] (by simp)
  intro y hy
  obtain rfl : y=(phaseLabel v p).2 := by simpa using hy
  exact List.mem_flatMap.mpr ⟨_,hd,List.mem_map.mpr
    ⟨_,List.mem_range.mpr hj,Prod.ext he rfl⟩⟩

theorem late_offer (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X) (N : Nat) :
    Offer s N X (bill (labels s P v) (X%v.1))
      (fun w => bill (tickets (stains s P v) v w) (X%v.1)) := by
  refine ⟨fun hh => encode hv (fun _ hy => first_at h hp hg hy) hh,?_⟩
  intro w hs
  obtain ⟨i,_,hl,hu,hb⟩ := hs
  exact credit hv hl hu (late_stain h hp hg hl hb)

theorem choose (h : HighwayFrom s 0 P v) (hv : 0<v.1)
    (hc : 0≤c) (hc' : c<v.1) :
    ∃ X N, X%v.1=c ∧ s.pos.1<X ∧ X+9≤(run s N).pos.1 ∧
      ∀ i, i<2*P*P → (run s i).pos.1<X := by
  obtain ⟨X,hx,hm⟩ := select (s.pos.1+1+(2*P*P:Nat)) hv hc hc'
  let n := (X+9-s.pos.1).toNat
  refine ⟨X,P*n,hm,by omega,?_,?_⟩
  · have := step_bound h hv n
    unfold n at *
    omega
  · intro i hi
    have := prefix_bound s i
    omega

theorem six_east (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1) :
    6*v.1.natAbs≤(rankZeroReps P (readColor s)).length+
      weight v.1.natAbs 1*(dark P (readColor s)).length := by
  rw [←assets_length]
  apply accumulate 0
  intro c hc hc'
  obtain ⟨Y,n,hm,hs,he,hg⟩ := choose h hv hc (by omega)
  rw [←hm,assets_bill,Nat.one_mul]
  exact (late_offer h hp hv hg n).nine hs he

theorem along (h : HighwayFrom s T P v) (hp : 0<P) (R : Nat)
    (bound : ∀ {u : State} {w : Point}, HighwayFrom u 0 P w → 0<P → 0<w.1 →
      (5+R)*w.1.natAbs≤(rankZeroReps P (readColor u)).length+
        weight w.1.natAbs R*(dark P (readColor u)).length) :
    (5+R)*peak v≤(rankZeroReps P (readColor (run s T))).length+
      weight (peak v) R*(dark P (readColor (run s T))).length := by
  obtain ⟨r,hr⟩ := align v
  by_cases hzero : peak v=0
  · simp [hzero]
  have hh := bound ((onset h).rotate r) hp (by omega)
  rw [hr,show readColor (rotateState r (run s T))=readColor (run s T) from
    funext (rotate_readColor r (run s T))] at hh
  simpa using hh

theorem quotient (h : HighwayFrom s T P v) (hp : 0<P) :
    6*peak v≤(rankZeroReps P (readColor (run s T))).length+
      weight (peak v) 1*(dark P (readColor (run s T))).length :=
  along h hp 1 six_east

end LangtonsAnt.Basin.Tier
