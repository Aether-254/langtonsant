import FoldDepth

/-!
# Finite weighted lists

A unit of travel permits changes −2, 0 or 2. Larger payments permit
only the two changes of magnitude twice the payment. This generates
the lists by successive increments instead of choosing each height
from an independent absolute alphabet.
-/

namespace LangtonsAnt.FreshPieces.Fold

def choices (x : Int) (n : Nat) : List Int :=
  if n=1 then [x-2,x,x+2] else [x-2*(n:Int),x+2*(n:Int)]

def menus : Nat → Nat → Int → List (List Int)
  | 0,_,_ => [[]]
  | k+1,C,x => [] :: (List.range C).flatMap (fun i =>
      (choices x (i+1)).flatMap (fun y =>
        (menus k (C-(i+1)) y).map (y::·)))

def pool (B : Nat) := menus (allowance B) (allowance B) 0

def quota (B : Nat) := (B-2)/4

def starts (B : Nat) := menus (quota B) (allowance B) 0

variable {n k B C : Nat} {x y : Int} {l : List Int}

theorem choices_iff (hn : 0<n) :
    y∈choices x n ↔ (y-x)%2=0 ∧ toll x y=n := by
  rw [choices,toll]
  split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem even_cons : EvenAt x (y::l) ↔ (y-x)%2=0 ∧ EvenAt y l := by
  constructor
  · intro h
    have hy := h y List.mem_cons_self
    refine ⟨hy,?_⟩
    intro z hz
    have := h z (List.mem_cons_of_mem _ hz)
    omega
  rintro ⟨hy,h⟩ z hz
  rcases List.mem_cons.mp hz with he|hm
  · rwa [he]
  have := h z hm
  omega

theorem menus_iff : l∈menus k C x ↔ l.length≤k ∧ EvenAt x l ∧ expense x l≤C := by
  induction k generalizing l C x with
  | zero =>
    cases l with
    | nil => simp [menus,expense,EvenAt]
    | cons y l => simp [menus]
  | succ k ih =>
    cases l with
    | nil => simp [menus,expense,EvenAt]
    | cons y l =>
      rw [menus,List.mem_cons,even_cons,expense,List.length_cons]
      constructor
      · rintro (h|h)
        · contradiction
        obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp h
        obtain ⟨z,hz,he⟩ := List.mem_flatMap.mp hh
        obtain ⟨r,hr,he'⟩ := List.mem_map.mp he
        obtain ⟨rfl,rfl⟩ := List.cons.inj he'
        obtain ⟨he,ht⟩ := (choices_iff (by omega)).mp hz
        obtain ⟨hl,hq,hg⟩ := ih.mp hr
        have := List.mem_range.mp hi
        exact ⟨by omega,⟨he,hq⟩,by omega⟩
      rintro ⟨hl,⟨he,hq⟩,hg⟩
      have hp : 0<toll x y := by rw [toll];omega
      right
      apply List.mem_flatMap.mpr
      refine ⟨toll x y-1,List.mem_range.mpr (by omega),?_⟩
      rw [Nat.sub_add_cancel hp]
      apply List.mem_flatMap.mpr
      refine ⟨y,(choices_iff hp).mpr ⟨he,rfl⟩,List.mem_map.mpr ⟨l,?_,rfl⟩⟩
      exact ih.mpr ⟨by omega,hq,by omega⟩

theorem pool_iff : l∈pool B ↔ EvenAt 0 l ∧ expense 0 l≤allowance B := by
  rw [pool,menus_iff]
  exact ⟨And.right,fun h => ⟨Nat.le_trans (length_le_expense 0 l) h.2,h⟩⟩

theorem starts_iff : l∈starts B ↔ l.length≤quota B ∧ l∈pool B := by
  rw [starts,menus_iff,pool_iff]

#print axioms choices_iff
#print axioms menus_iff
#print axioms pool_iff
#print axioms starts_iff

end LangtonsAnt.FreshPieces.Fold
