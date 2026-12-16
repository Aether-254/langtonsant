import QuietMarksBall

/-!
# A common ordinal for all membership and distance questions

The chosen endpoint can be the left or right one. The mask cap
k and the selected endpoint's actual scalar distance H are known;
they can be identical. There is no pose, hue clock or color list
in this side information.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open Pigment
open XorArea (support)

def packet (s : State) (a n : Nat) (right : Bool) : Key :=
  (Ledger.tape (run s a) n,mask s a n right)

def send (s : State) (a n k : Nat) (right : Bool) :=
  (roster n k).idxOf (packet s a n right)

def fetch (n k v : Nat) := (roster n k)[v]?.getD ([],[])

def answer (right : Bool) (H n k v i : Nat) :=
  let p := fetch n k v
  read right H p.1 p.2 i

def locate (right : Bool) (n k v j i : Nat) :=
  let p := fetch n k v
  queryBit right p.1 p.2 j i

variable {s : State} {a n k j i : Nat} {right : Bool}

theorem fits (h : cost s (a+anchor right n)≤k) :
    send s a n k right<size n k :=
  List.idxOf_lt_length_iff.mpr (stored h)

theorem retrieved (h : cost s (a+anchor right n)≤k) :
    fetch n k (send s a n k right)=packet s a n right := by
  have hx : (roster n k).idxOf (packet s a n right)<(roster n k).length := fits h
  rw [fetch,send,List.getElem?_eq_getElem hx,List.getElem_idxOf hx]
  rfl

theorem exact_bit (h : cost s (a+anchor right n)≤k) (hj : j<n) (hi : i≤n) :
    locate right n k (send s a n k right) j i=
      decide ((run s (a+j)).pos∈support s (a+i)) := by
  rw [locate,retrieved h]
  exact membership (recovery _ _) (Prism.width (physical _ _)) hj hi right

theorem correct (h : cost s (a+anchor right n)≤k) (hi : i≤n) :
    answer right (cost s (a+anchor right n)) n k (send s a n k right) i=
      cost s (a+i) := by
  rw [answer,retrieved h]
  exact recover (recovery _ _) (Prism.width (physical _ _)) hi right

theorem shared (h : cost s (a+anchor right n)≤k) :
    ∃ v<size n k,
      (∀ i, i≤n → answer right (cost s (a+anchor right n)) n k v i=cost s (a+i)) ∧
      (∀ j, j<n → ∀ i, i≤n → locate right n k v j i=
        decide ((run s (a+j)).pos∈support s (a+i))) :=
  ⟨send s a n k right,fits h,fun _ => correct h,fun _ hj _ => exact_bit h hj⟩

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
