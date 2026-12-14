import FoldExpense

/-!
# Weighted variation of a chronological list

A repeated height still costs one clock tick (four ant steps).
All heights in a list at one column have a common parity. The
chronological lower bound is insensitive to the chosen origin.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def expense : Int → List Int → Nat
  | _,[] => 0
  | y,z::zs => toll y z+expense z zs

def EvenAt (y : Int) (l : List Int) := ∀ z, z∈l → (z-y)%2=0

variable {s : State} {X d : Int} {a n : Nat} {is : List Nat} {l : List Int}

theorem expense_shift (x d : Int) (l : List Int) :
    expense (x+d) (l.map (·+d))=expense x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,expense,expense,ih,toll,toll,show y+d-(x+d)=y-x by omega]

theorem length_le_expense (x : Int) (l : List Int) : l.length≤expense x l := by
  induction l generalizing x with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    rw [List.length_cons,expense,toll]
    have := ih y
    omega

private theorem remaining (ha : Crossing X s a) (ha' : a<n)
    (he : eastEntries X s n=eastEntries X s (a+1)++is) :
    a+1+4*expense (row s a) (is.map (row s))≤n := by
  induction is generalizing a with
  | nil => simp only [List.map_nil,expense];omega
  | cons b is ih =>
    obtain ⟨hab,hb',hb,_,he'⟩ := next_entry (by omega) he
    have hh := ih hb hb' he'
    have := gap_cost ha hb hab
    rw [List.map_cons,expense]
    omega

theorem ledger_cost (hs : s.pos.1=0) (hd : s.dir=.east)
    (he : (eastEntries X s n).map (row s)=heights (d,l)) :
    EvenAt 0 l ∧ 2*X+4*(expense 0 l:Int)≤n := by
  simp only [heights,List.map_cons,Int.zero_add] at he
  cases hh : eastEntries X s n with
  | nil => rw [hh,List.map_nil] at he;contradiction
  | cons a is =>
    rw [hh,List.map_cons] at he
    obtain ⟨hy,hl⟩ := List.cons.inj he
    have he₀ : eastEntries X s n=eastEntries X s 0++a::is := hh
    obtain ⟨_,ha',ha,_,he'⟩ := next_entry (Nat.zero_le _) he₀
    constructor
    · intro z hz
      have hm : z+d∈is.map (row s) := by rw [hl];exact List.mem_map.mpr ⟨z,hz,rfl⟩
      obtain ⟨b,hb,hx⟩ := List.mem_map.mp hm
      have hc : b∈eastEntries X s n := by rw [hh];exact List.mem_cons_of_mem _ hb
      have := row_even (mem_eastEntries.mp hc).2 ha
      omega
    have hx := remaining ha ha' he'
    rw [hy,hl] at hx
    have hz := expense_shift 0 d l
    rw [Int.zero_add] at hz
    rw [hz] at hx
    have := arrival_cost hs hd ha
    omega

#print axioms expense_shift
#print axioms length_le_expense
#print axioms ledger_cost

end LangtonsAnt.FreshPieces.Fold
