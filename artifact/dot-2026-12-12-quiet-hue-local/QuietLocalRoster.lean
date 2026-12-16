import QuietLocalDecode

/-!
# Public caps on distinct sites, reduced slots and local cost

All three caps are parameters of the code. They need not be
known accurately and are not deduced from the scalar endpoints.
The physical key belongs to exactly those bounded rosters for
which its three measurements are at most the corresponding caps.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open Pigment.Prism (span tree)
open HuePair (charge row)
open HueMarks (Key Word mask)

def table (n d t : Nat) :=
  (HueMirror.tint n false).filter fun w => decide (span w≤d ∧ weight w≤t)

def roster (n d t k : Nat) := (table n d t).flatMap (row k)

def size (n d t k : Nat) := (roster n d t k).length

def fetch (n d t k v : Nat) : Key := (roster n d t k)[v]?.getD ([],[])

def Fits (s : State) (a n d t k : Nat) :=
  width s a n≤d ∧ slots s a n≤t ∧ bill s a n≤k

variable {s : State} {a n d t k K : Nat} {w u : Word}

theorem selected : w∈table n d t ↔ w∈HueMirror.tint n false ∧ span w≤d ∧ weight w≤t := by
  simp [table]

theorem included : table n d t⊆tree n :=
  fun {_} hw => (HueMirror.selected.mp (selected.mp hw).1).1

theorem eligible :
    (w,u)∈roster n d t k ↔ w∈table n d t ∧ u∈HuePair.labels (HuePair.parity w) k := by
  constructor
  · intro hh
    obtain ⟨z,hz,hs⟩ := List.mem_flatMap.mp hh
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hs
    cases he
    exact ⟨hz,hv⟩
  rintro ⟨hw,hu⟩
  exact List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨u,hu,rfl⟩⟩

theorem exact_fit : key s a n∈roster n d t k ↔ Fits s a n d t k := by
  rw [key,eligible,selected,span_eq,weight_eq,accepted,and_iff_right (kept s a n),Fits,and_assoc]

theorem packed (h : Fits s a n d t k) :
    ∃ v<size n d t k, Decodes s a n (fetch n d t k v) := by
  have hx := List.idxOf_lt_length_iff.mpr (exact_fit.mpr h)
  refine ⟨_,hx,?_⟩
  rw [fetch,List.getElem?_eq_getElem hx,List.getElem_idxOf hx]
  exact decode s a n

theorem price (n d t k : Nat) :
    size n d t k=((table n d t).map (charge k)).sum := by
  simp only [size,roster,List.length_flatMap,row,List.length_map,HuePair.exact_toll]
  rfl

theorem zero (d t k : Nat) : size 0 d t k=1 := by
  have h : table 0 d t=[[]] := by
    change List.filter _ [[]]=[[]]
    simp [show span []=0 by rfl,show weight []=0 by rfl]
  rw [price,h]
  rfl

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
