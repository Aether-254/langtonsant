import BasinScreenBand
import BasinTierRate

/-!
# One ticket per affected projected cyclic start

Neither different black heights in the same residue nor different
dark residues in one width-w interval cause duplicate payment.
-/
namespace LangtonsAnt.Basin.Screen
open Tier Spray Ripple.Fibre

def residues (s : State) (P : Nat) (v : Point) :=
  Wing.unique ((stains s P v).map Prod.fst)

def cards (m : Int) (xs : List Int) (w : Nat) :=
  (shadow m xs w).map fun c => (c,(0:Int))

def cost (m : Int) (xs : List Int) (R : Nat) :=
  (shadow m xs 1).length+2*(shadow m xs 3).length+R*(shadow m xs 9).length

def bank (s : State) (P : Nat) (v : Point) (R : Nat) :=
  let f := cards v.1 (residues s P v)
  labels s P v ++ f 1 ++ copies (f 3) 2 ++ copies (f 9) R

variable {s : State} {P T N w : Nat} {X c : Int} {v p : Point}

theorem residue_iff : c∈residues s P v ↔
    ∃ i∈dark P (readColor s), (run s i).pos.1%v.1=c := by
  simp only [residues,Wing.unique_iff,stains,List.map_map,List.mem_map,
    Function.comp_apply,phaseLabel]

theorem normal (s : State) (P : Nat) (hv : 0<v.1) : Normal v.1 (residues s P v) := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := residue_iff.mp hc
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hv⟩

theorem residue_le (s : State) (P : Nat) (v : Point) :
    (residues s P v).length≤(dark P (readColor s)).length := by
  simpa only [residues,stains,List.length_map] using
    Wing.unique_le ((stains s P v).map Prod.fst)

theorem bank_size (s : State) (P R : Nat) (v : Point) :
    (bank s P v R).length=(rankZeroReps P (readColor s)).length+cost v.1 (residues s P v) R := by
  simp only [bank,cards,cost,List.length_append,copies_size,labels,List.length_map,Nat.add_assoc]

theorem bank_bill (s : State) (P R : Nat) (v : Point) (c : Int) :
    bill (bank s P v R) c=bill (labels s P v) c+
      bill (cards v.1 (residues s P v) 1) c+2*bill (cards v.1 (residues s P v) 3) c+
      R*bill (cards v.1 (residues s P v) 9) c := by
  simp only [bank,bill_append,copies_bill]

theorem issue (hx : X≤p.1) (hx' : p.1<X+w) (hd : phaseLabel v p∈stains s P v) :
    1≤bill (cards v.1 (residues s P v) w) (X%v.1) := by
  have hr : p.1%v.1∈residues s P v :=
    Wing.unique_iff _ |>.mpr (List.mem_map.mpr ⟨_,hd,rfl⟩)
  have hc : X%v.1∈shadow v.1 (residues s P v) w := by
    apply shadow_iff.mpr
    refine ⟨_,hr,(p.1-X).toNat,by omega,?_⟩
    rw [Int.emod_sub_emod,Int.toNat_of_nonneg (by omega),show p.1-(p.1-X)=X by omega]
  apply at_least _ [0] (by simp)
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact List.mem_map.mpr ⟨_,hc,rfl⟩

theorem offer (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X) (N : Nat) :
    Offer s N X (bill (labels s P v) (X%v.1))
      (fun w => bill (cards v.1 (residues s P v) w) (X%v.1)) := by
  refine ⟨fun hh => encode hv (fun _ hy => first_at h hp hg hy) hh,?_⟩
  intro w hs
  obtain ⟨i,_,hl,hu,hb⟩ := hs
  exact issue hl hu (late_stain h hp hg hl hb)

theorem east (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1) :
    6*v.1.natAbs≤(rankZeroReps P (readColor s)).length+cost v.1 (residues s P v) 1 := by
  rw [←bank_size]
  apply accumulate 0
  intro c hc hc'
  obtain ⟨Y,n,hm,hs,he,hg⟩ := Tier.choose h hv hc (by omega)
  rw [←hm,bank_bill,Nat.one_mul]
  exact (offer h hp hv hg n).nine hs he

end LangtonsAnt.Basin.Screen
