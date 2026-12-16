import PunchWhite

/-!
# Decoding a punctured index into the original bounded seed space
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

open Corner.Tip Span

def fill (hs : List Nat) : List Nat → Nat → List Bool
  | [],_ => []
  | i::is,r => if i∈hs then false::fill hs is r
                else decide (r%2=1)::fill hs is (r/2)

theorem fill_size (hs xs : List Nat) (r : Nat) : (fill hs xs r).length=xs.length := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [fill];split <;> rw [List.length_cons,List.length_cons,ih]

theorem fill_pack {f : Nat → Bool} {hs : List Nat} (h : ∀ i∈hs, f i=false)
    (xs : List Nat) : fill hs xs (pack f (free hs xs))=xs.map f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [fill,List.map_cons]
    by_cases hi : i∈hs
    · have he : free hs (i::xs)=free hs xs := by
        rw [free,List.filter_cons_of_neg (by simp [hi])];rfl
      rw [ite_eq_left hi,he,h i hi,ih]
    have he : free hs (i::xs)=i::free hs xs := by
      rw [free,List.filter_cons_of_pos (by simp [hi])];rfl
    rw [ite_eq_right hi,he,pack]
    generalize ht : pack f (free hs xs)=n at *
    cases hf : f i
    · rw [ite_eq_right (by decide : ¬false=true),show (2*n+0)/2=n by omega,ih]
      simp
    rw [ite_eq_left rfl,show (2*n+1)/2=n by omega,ih,decide_eq_true (by omega : (2*n+1)%2=1)]

theorem bits_pack (xs : List Bool) : Code.bits xs.length (pack id xs)=xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,pack,Code.bits]
    generalize he : pack id bs=n at *
    cases b <;> simp only [id,ite_true,Bool.false_eq_true,ite_false]
    · rw [show (2*n+0)/2=n by omega,ih];simp
    rw [show (2*n+1)/2=n by omega,ih,decide_eq_true (by omega : (2*n+1)%2=1)]

def inflate (p a r : Nat) := pack id (fill (holes p a) (List.range (window p a)) r)

theorem inflate_lt (p a r : Nat) : inflate p a r<limit p a := by
  have hh := pack_lt id (fill (holes p a) (List.range (window p a)) r)
  rw [fill_size,List.length_range] at hh
  exact hh

theorem decode (p a r : Nat) :
    Code.bits (window p a) (inflate p a r)=fill (holes p a) (List.range (window p a)) r := by
  have hh := bits_pack (fill (holes p a) (List.range (window p a)) r)
  rw [fill_size,List.length_range] at hh
  exact hh

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fill_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fill_pack
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.bits_pack
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.inflate_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.decode
