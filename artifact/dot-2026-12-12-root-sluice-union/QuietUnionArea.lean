import QuietUnionMax

/-!
# Integrating rank unions on arbitrary windows

The measure at (C,j) is the number of snapshots covered by
at least one interval in that hue and rank. In particular
coincident pieces are never charged twice.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue total)
open RankClip (over)
open Tubes (area)
noncomputable section

def offsets (s : State) (E : List View) (C : Hue) (j a z : Nat) :=
  (List.range (z-a)).filter (fun u => decide (mask s E C j (a+u)=1))

def bill (s : State) (E : List View) (a z : Nat) :=
  total (fun C => over (fun j => (offsets s E C j a z).length) (capacity E C))

def shared (s : State) (E F : List View) (i : Nat) :=
  total (fun C => min (load s E C i) (load s F C i))

variable {s : State} {E F : List View} {C : Hue} {i j a z : Nat}

theorem offset :
    i∈offsets s E C j a z ↔ i<z-a ∧ ∃ e∈E, bit s e C j (a+i)=1 := by
  simp [offsets,mask_one]

theorem measure (s : State) (E : List View) (C : Hue) (j a z : Nat) :
    area (mask s E C j) a z=(offsets s E C j a z).length := by
  unfold area offsets
  induction List.range (z-a) with
  | nil => rfl
  | cons u us ih =>
    have := binary s E C j (a+u)
    rcases (show mask s E C j (a+u)=0 ∨ mask s E C j (a+u)=1 by omega) with h|h <;>
      simp [h,ih,Nat.add_comm]

theorem integrate (s : State) (E : List View) (a z : Nat) :
    area (envelope s E) a z=bill s E a z := by
  have ht (C : Hue) : area (load s E C) a z=
      over (fun j => (offsets s E C j a z).length) (capacity E C) := by
    have he := RankClip.time_sum (mask s E C) (capacity E C) a z
    simp only [measure] at he
    exact he
  change area (fun i => total (fun C => load s E C i)) a z=_
  unfold total
  rw [Tubes.add,Tubes.add,Tubes.add,ht,ht,ht,ht]
  rfl

theorem window (h : Valid s E) (a z : Nat) :
    bill s E a z≤area (HueArea.count s (pool E)) a z := by
  rw [←integrate]
  exact Tubes.compare (pointwise h) _ _

theorem unrestricted (h : Valid s E) (a z : Nat) :
    bill s E a z≤area (fun i => (XorArea.support s i).length) a z := by
  rw [←integrate]
  exact Tubes.compare (full h) _ _

theorem double_count (hE : Valid s E) (hF : Valid s F) (i : Nat) :
    envelope s (E++F) i+shared s E F i=envelope s E i+envelope s F i := by
  have he (C : Hue) :
      load s (E++F) C i+min (load s E C i) (load s F C i)=load s E C i+load s F C i := by
    rw [merge hE hF]
    omega
  have h₁ := he (false,false)
  have h₂ := he (false,true)
  have h₃ := he (true,false)
  have h₄ := he (true,true)
  simp only [envelope,shared,total]
  omega

theorem inclusion (hE : Valid s E) (hF : Valid s F) (a z : Nat) :
    bill s (E++F) a z+area (shared s E F) a z=bill s E a z+bill s F a z := by
  rw [←integrate,←integrate,←integrate,←Tubes.add,←Tubes.add]
  exact congrArg (fun f => area f a z) (funext (double_count hE hF))

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
