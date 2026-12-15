import Std

/-!
# A swap need only remember two short boundary windows

The cut is half-open [l,l+w). Even when it falls inside a tile,
equal eight-bit windows starting at both cuts let us treat each
tile as entirely swapped or entirely unchanged, according to its
first position.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 600000
variable {xs ys : List Bool} {l w i j : Nat}

def bit (xs : List Bool) (k : Nat) := xs[k]?.getD false

def window (xs : List Bool) (l : Nat) :=
  (List.range 8).map fun j => bit xs (l+j)

def region (l w i : Nat) := decide (l≤i ∧ i<l+w)

def splice (l w : Nat) (xs ys : List Bool) :=
  xs.take l ++ (ys.drop l).take w ++ xs.drop (l+w)

def Guards (l w : Nat) (xs ys : List Bool) :=
  window xs l=window ys l ∧ window xs (l+w)=window ys (l+w)

theorem Guards.symm (g : Guards l w xs ys) : Guards l w ys xs :=
  ⟨g.1.symm,g.2.symm⟩

theorem window_length (xs : List Bool) (n : Nat) : (window xs n).length=8 := by
  simp [window]

theorem agrees (g : window xs l=window ys l) (a : l≤i) (b : i<l+8) :
    bit xs i=bit ys i := by
  rw [window,window,List.map_inj_left] at g
  have e := g (i-l) (List.mem_range.mpr (by omega))
  rwa [show l+(i-l)=i by omega] at e

theorem splice_len (e : xs.length=ys.length) (h : l+w≤xs.length) :
    (splice l w xs ys).length=xs.length := by
  simp only [splice,List.length_append,List.length_take,List.length_drop]
  omega

theorem splice_at (e : xs.length=ys.length) (h : l+w≤xs.length) (i : Nat) :
    bit (splice l w xs ys) i = if region l w i then bit ys i else bit xs i := by
  have u : (xs.take l).length=l := by rw [List.length_take];omega
  have v : ((ys.drop l).take w).length=w := by
    rw [List.length_take,List.length_drop];omega
  unfold splice bit
  rw [List.append_assoc]
  by_cases h1 : i<l
  · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt h1,
      ite_eq_right (by simp [region];omega)]
  rw [List.getElem?_append_right (by omega),u]
  by_cases h2 : i<l+w
  · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt (by omega),
      List.getElem?_drop,show l+(i-l)=i by omega,
      ite_eq_left (by simp [region];omega)]
  rw [List.getElem?_append_right (by omega),v,List.getElem?_drop,
    show l+w+(i-l-w)=i by omega,ite_eq_right (by simp [region,h2])]

theorem transfer (e : xs.length=ys.length) (h : l+w≤xs.length)
    (g : Guards l w xs ys) (i : Nat) (j : Nat) (z : j<8) :
    bit (splice l w xs ys) (i+j) =
      if region l w i then bit ys (i+j) else bit xs (i+j) := by
  rw [splice_at e h,region,region]
  simp only [decide_eq_true_eq]
  split <;> split
  · rfl
  · exact (agrees g.1 (by omega) (by omega)).symm
  · exact agrees g.2 (by omega) (by omega)
  rfl

theorem bit_ext (e : xs.length=ys.length)
    (h : ∀ i<xs.length, bit xs i=bit ys i) : xs=ys := by
  apply List.ext_getElem e
  intro i a b
  have t := h i a
  rw [bit,bit,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at t
  exact t

#print axioms splice_len
#print axioms splice_at
#print axioms transfer
#print axioms bit_ext
end LangtonsAnt.Pigment.Wicker
