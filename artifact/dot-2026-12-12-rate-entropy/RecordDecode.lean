import RecordCode

/-!
# Decoding a sparse word with arbitrary zero padding

Only the original word length n, the remainder width q, and the
padded code are needed. Fuel n suffices: every emitted flag consumes
at least one original bit. Padding creates only trailing zeroes.
-/
namespace LangtonsAnt.FinitePassage.Span.Code

def expand (q n : Nat) : Nat → List Bool → List Bool
  | 0,_ => List.replicate n false
  | _+1,[] => List.replicate n false
  | m+1,false::ys => List.replicate (2^q) false ++ expand q n m ys
  | m+1,true::ys =>
    List.replicate (readBits q ys) false ++ true::expand q n m (ys.drop q)

def decode (q n : Nat) (ys : List Bool) : List Bool := (expand q n n ys).take n

private theorem zeros {c d : Nat} (h : c≤d) (xs : List Bool) :
    ∃ ys, List.replicate d false ++ xs = List.replicate c false ++ ys := by
  refine ⟨List.replicate (d-c) false ++ xs,?_⟩
  rw [←List.append_assoc,List.replicate_append_replicate,Nat.add_sub_of_le h]

private theorem expand_encode {q r n m : Nat} (xs : List Bool) (hr : r<2^q)
    (hn : r+xs.length≤n) (hm : xs.length≤m) (p : Nat) :
    ∃ ys, expand q n m (encode q r xs ++ List.replicate p false) =
      List.replicate r false ++ xs ++ ys := by
  induction xs generalizing r m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hn
    simp only [encode,List.nil_append,List.append_nil]
    cases m with
    | zero => rw [expand];simpa only [List.append_nil] using zeros hn []
    | succ m =>
      cases p with
      | zero => rw [List.replicate_zero,expand];simpa only [List.append_nil] using zeros hn []
      | succ p =>
        rw [List.replicate_succ,expand]
        exact zeros (Nat.le_of_lt hr) _
  | cons x xs ih =>
    rw [List.length_cons] at hn hm
    cases m with
    | zero => omega
    | succ m =>
      cases x
      · rw [encode]
        by_cases h : r+1=2^q
        · obtain ⟨ys,hy⟩ := ih (r:=0) (m:=m) (Nat.two_pow_pos _) (by omega) (by omega)
          refine ⟨ys,?_⟩
          rw [ite_eq_left h,List.cons_append,expand,hy,←h,List.replicate_succ']
          simp only [List.replicate_zero,List.nil_append,List.append_assoc,List.cons_append]
        obtain ⟨ys,hy⟩ := ih (r:=r+1) (m:=m+1) (by omega) (by omega) (by omega)
        refine ⟨ys,?_⟩
        rw [ite_eq_right h,hy,List.replicate_succ']
        simp only [List.append_assoc,List.nil_append,List.cons_append]
      · obtain ⟨ys,hy⟩ := ih (r:=0) (m:=m) (Nat.two_pow_pos _) (by omega) (by omega)
        refine ⟨ys,?_⟩
        rw [encode,List.cons_append,List.append_assoc,expand,read_bits hr,
          List.drop_left' (bits_length _ _),hy]
        simp only [List.replicate_zero,List.nil_append,List.append_assoc,List.cons_append]

theorem decode_padded (q p : Nat) (xs : List Bool) :
    decode q xs.length (encode q 0 xs ++ List.replicate p false) = xs := by
  obtain ⟨ys,hy⟩ := expand_encode (q:=q) (m:=xs.length) (n:=xs.length) xs
    (Nat.two_pow_pos _) (by omega) (by omega) p
  rw [decode,hy,List.replicate_zero,List.nil_append,List.take_left]

end LangtonsAnt.FinitePassage.Span.Code

#print axioms LangtonsAnt.FinitePassage.Span.Code.decode_padded
