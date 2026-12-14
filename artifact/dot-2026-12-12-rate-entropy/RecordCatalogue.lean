import RecordDecode

/-!
# A single dictionary across all boards up to a witness

Every eligible length-n factor has a code of length at most D, hence
is in a dictionary of size 2^D. This dictionary does not depend on the
seed, the rectangle, or the starting time. D may be chosen from an
event cap; a factor outside the dictionary then certifies excess events.
-/
namespace LangtonsAnt.FinitePassage.Span

namespace Code

def binary : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binary n).map (false::·) ++ (binary n).map (true::·)

theorem binary_length (n : Nat) : (binary n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binary,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

theorem binary_has {xs : List Bool} {n : Nat} (h : xs.length=n) : xs∈binary n := by
  subst n
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [List.length_cons,binary,List.mem_append]
    cases x
    · exact .inl (List.mem_map.mpr ⟨xs,ih,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨xs,ih,rfl⟩)

def catalogue (q n D : Nat) : List (List Bool) := (binary D).map (decode q n)

theorem catalogue_length (q n D : Nat) : (catalogue q n D).length=2^D := by
  rw [catalogue,List.length_map,binary_length]

theorem catalogue_has {xs : List Bool} {n q D : Nat} (hx : xs.length=n)
    (h : n/(2^q)+(q+1)*(xs.filter id).length≤D) : xs∈catalogue q n D := by
  subst n
  have he := Nat.le_trans (encode_length q xs) h
  refine List.mem_map.mpr ⟨_,binary_has ?_,decode_padded q (D-(encode q 0 xs).length) xs⟩
  rw [List.length_append,List.length_replicate,Nat.add_sub_of_le he]

end Code

open Code

variable {s : State} {a b c d : Int} {t n q D : Nat}

theorem factor_weight (s : State) (a b c d : Int) (t n : Nat) :
    ((factor s a b c d t n).filter id).length=(events s a b c d t n).length := by
  rw [factor,List.filter_map,List.length_map]
  rfl

theorem factor_mem (h : n/(2^q)+(q+1)*(events s a b c d t n).length≤D) :
    factor s a b c d t n∈catalogue q n D := by
  apply catalogue_has (factor_length _ _ _ _ _ _ _)
  rwa [factor_weight]

/-- Finite certificate: missing from this dictionary proves a
translating block has already been witnessed by the right endpoint. -/
theorem dictionary_trigger (h : InkRectangle s a b c d)
    (hc : 0<recordCharge n)
    (hm : factor s a b c d t n∉catalogue q n (n/(2^q)+(q+1)*(2*n/recordCharge n))) :
    Witnessed s (t+n) := by
  apply Classical.byContradiction
  intro hn
  apply hm
  apply factor_mem
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [Nat.le_div_iff_mul_le hc,Nat.mul_comm]
  exact event_bound h hn

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.Code.catalogue_length
#print axioms LangtonsAnt.FinitePassage.Span.Code.catalogue_has
#print axioms LangtonsAnt.FinitePassage.Span.factor_mem
#print axioms LangtonsAnt.FinitePassage.Span.dictionary_trigger
