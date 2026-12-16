import QuietPairToll

/-!
# The two-endpoint physical roster

Prescribe a cap k on the *sum* of endpoint Hamming distances.
Store the left mask only; its right mate is forced by visit
parities. Reflection of the tape remains free.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open Pigment
open Pigment.Ledger (tape)
open HueMarks (Word Key mask cost anchor)
open HueMirror (representative)
open XorArea (support)

def row (k : Nat) (w : Word) : List Key :=
  (labels (parity w) k).map (fun u => (w,u))

def roster (n k : Nat) := (HueMirror.tint n false).flatMap (row k)

def size (n k : Nat) := (roster n k).length

def charge (k : Nat) (w : Word) := toll ((parity w).count true) ((parity w).count false) k

def packet (s : State) (a n : Nat) : Key := HueMirror.packet s a n false

def send (s : State) (a n k : Nat) := (roster n k).idxOf (packet s a n)

def fetch (n k v : Nat) := (roster n k)[v]?.getD ([],[])

def answer (H n k v i : Nat) :=
  let p := fetch n k v
  HueMarks.read false H p.1 p.2 i

def locate (n k v j i : Nat) :=
  let p := fetch n k v
  HueMarks.queryBit false p.1 p.2 j i

variable {s : State} {a n k : Nat}

theorem price (n k : Nat) :
    size n k=((HueMirror.tint n false).map (charge k)).sum := by
  simp only [size,roster,List.length_flatMap,row,List.length_map,exact_toll]
  rfl

theorem annotated (h : cost s a+cost s (a+n)≤k) :
    mask s a n false∈labels (parity (representative (tape (run s a) n))) k := by
  have hw := HueMarks.physical (run s a) n
  apply (admissible _ _ _).mpr
  constructor
  · rw [HueMarks.length,width,HueMirror.same_span hw]
  rw [coupled (HueMirror.recovered (run s a) n) (Prism.width (HueMirror.included hw))]
  exact Nat.le_trans (Nat.add_le_add (HueMarks.sparse _ _ _ _) (HueMarks.sparse _ _ _ _)) h

theorem stored (h : cost s a+cost s (a+n)≤k) : packet s a n∈roster n k := by
  have hw := HueMarks.physical (run s a) n
  exact List.mem_flatMap.mpr ⟨representative (tape (run s a) n),
    HueMirror.selected.mpr ⟨HueMirror.included hw,HueMirror.white _⟩,
    List.mem_map.mpr ⟨mask s a n false,annotated h,rfl⟩⟩

theorem fits (h : cost s a+cost s (a+n)≤k) : send s a n k<size n k :=
  List.idxOf_lt_length_iff.mpr (stored h)

theorem retrieved (h : cost s a+cost s (a+n)≤k) :
    fetch n k (send s a n k)=packet s a n := by
  have hx : (roster n k).idxOf (packet s a n)<(roster n k).length := fits h
  rw [fetch,send,List.getElem?_eq_getElem hx,List.getElem_idxOf hx]
  rfl

theorem shared (h : cost s a+cost s (a+n)≤k) :
    ∃ v<size n k, (∀ i, i≤n → answer (cost s a) n k v i=cost s (a+i)) ∧
      (∀ j, j<n → ∀ i, i≤n → locate n k v j i=
        decide ((run s (a+j)).pos∈support s (a+i))) := by
  have hw := Prism.width (HueMirror.included (HueMarks.physical (run s a) n))
  refine ⟨send s a n k,fits h,?_,?_⟩
  · intro i hi
    rw [answer,retrieved h]
    exact HueMarks.recover (HueMirror.recovered _ _) hw hi false
  intro j hj i hi
  rw [locate,retrieved h]
  exact HueMarks.membership (HueMirror.recovered _ _) hw hj hi false

end LangtonsAnt.BlackCountBound.Sluice.HuePair
