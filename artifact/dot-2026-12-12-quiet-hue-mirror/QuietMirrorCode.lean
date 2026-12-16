import QuietMirrorRoster

/-!
# The smaller physical code needs no reflection flag

Canonicalizing the tape leaves all query coincidences unchanged.
The original mask can be used with that tape; it refers to the
actual orbit's endpoint, not the mirrored board's coloring.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMirror
open Pigment
open Pigment.Ledger (tape)
open HueMarks (Word Key anchor mask cost chooseRight Limited)
open XorArea (support)

def packet (s : State) (a n : Nat) (right : Bool) : Key :=
  (representative (tape (run s a) n),mask s a n right)

def send (s : State) (a n k : Nat) (right : Bool) :=
  (roster n k).idxOf (packet s a n right)

def fetch (n k v : Nat) := (roster n k)[v]?.getD ([],[])

def answer (right : Bool) (H n k v i : Nat) :=
  let p := fetch n k v
  HueMarks.read right H p.1 p.2 i

def locate (right : Bool) (n k v j i : Nat) :=
  let p := fetch n k v
  HueMarks.queryBit right p.1 p.2 j i

variable {s : State} {a n k : Nat} {right : Bool}

theorem stored (h : cost s (a+anchor right n)≤k) :
    packet s a n right∈roster n k := by
  let w := tape (run s a) n
  have hw := HueMarks.physical (run s a) n
  refine List.mem_flatMap.mpr ⟨representative w,selected.mpr ⟨included hw,white _⟩,
    List.mem_map.mpr ⟨mask s a n right,?_,rfl⟩⟩
  rw [same_span hw,←HueMarks.length s a n right]
  exact HueMarks.mask_mem (Nat.le_trans (HueMarks.sparse _ _ _ _) h)

theorem fits (h : cost s (a+anchor right n)≤k) :
    send s a n k right<size n k :=
  List.idxOf_lt_length_iff.mpr (stored h)

theorem retrieved (h : cost s (a+anchor right n)≤k) :
    fetch n k (send s a n k right)=packet s a n right := by
  have hx : (roster n k).idxOf (packet s a n right)<(roster n k).length := fits h
  rw [fetch,send,List.getElem?_eq_getElem hx,List.getElem_idxOf hx]
  rfl

theorem shared (h : cost s (a+anchor right n)≤k) :
    ∃ v<size n k,
      (∀ i, i≤n → answer right (cost s (a+anchor right n)) n k v i=cost s (a+i)) ∧
      (∀ j, j<n → ∀ i, i≤n → locate right n k v j i=
        decide ((run s (a+j)).pos∈support s (a+i))) := by
  have hw := Prism.width (included (HueMarks.physical (run s a) n))
  refine ⟨send s a n k right,fits h,?_,?_⟩
  · intro i hi
    rw [answer,retrieved h]
    exact HueMarks.recover (recovered _ _) hw hi right
  intro j hj i hi
  rw [locate,retrieved h]
  exact HueMarks.membership (recovered _ _) hw hj hi right

theorem limited (n k : Nat) : Limited n k (size n k) := by
  refine ⟨fun A B => answer (chooseRight A B) (min A B) n k,?_⟩
  intro s a h
  obtain ⟨v,hv,hd,_⟩ := shared (Nat.le_trans (Nat.le_of_eq (HueMarks.chosen s a n)) h)
  rw [HueMarks.chosen] at hd
  exact ⟨v,hv,hd⟩

theorem empty (k : Nat) : size 0 k=1 := by rfl

theorem price (n k : Nat) :
    10^n*size n k≤7*17^n*Gloss.volume n k := by
  by_cases hn : 0<n
  · exact positive_price hn k
  rw [show n=0 by omega,empty,Gloss.volume]
  decide

end LangtonsAnt.BlackCountBound.Sluice.HueMirror
