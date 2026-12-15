import RibbonFilter

/-!
# Decomposing a sparse lane set

Each live bit at index i corresponds to observing the same two
starting arrays shifted by i. Rather than compute a logarithm or
iterate over gaps, the checker extracts the least one-bit as 2^i
and divides the two arrays by this number. A positive certificate
therefore discharges every selected bit, even for overlapping views.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def cover : Nat → Nat → (Nat → Bool) → Bool
  | 0, m, _ => Nat.beq m 0
  | n+1, m, g => Nat.beq m 0 ||
      let rest := Nat.land m (Nat.sub m 1)
      g (Nat.xor m rest) && cover n rest g

theorem least_lane {m i : Nat} (hm : m.testBit i=true) (hr : (m-1).testBit i=false) :
    m ^^^ (m &&& (m-1))=2^i := by
  induction i generalizing m with
  | zero =>
    have ho : m%2=1 := by simpa [Nat.testBit_zero] using hm
    have he : m/2=(m-1)/2 := by omega
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
    cases j with
    | zero => rw [hm,hr];rfl
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,he]
      cases ((m-1)/2).testBit j <;> simp
  | succ i ih =>
    rw [Nat.testBit_succ] at hm hr
    have hd : m/2≠(m-1)/2 := by
      intro he;rw [he,hr] at hm;contradiction
    have he : (m-1)/2=m/2-1 := by omega
    rw [he] at hr
    have hh := ih hm hr
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
    cases j with
    | zero =>
      rw [Nat.testBit_zero,decide_eq_false (show ¬m%2=1 by omega)];simp
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,he,←Nat.testBit_and,←Nat.testBit_xor,hh,
        Nat.testBit_two_pow]
      simp

theorem cover_sound {m i n : Nat} {g : Nat → Bool} (hh : cover n m g=true)
    (hm : m.testBit i=true) : g (2^i)=true := by
  induction n generalizing m with
  | zero => rw [cover,live hm] at hh;contradiction
  | succ n ih =>
    rw [cover,live hm,Bool.false_or,Bool.and_eq_true] at hh
    cases he : (m-1).testBit i
    · rw [←least_lane hm he];exact hh.1
    exact ih (m:=m &&& (m-1)) hh.2 (by rw [Nat.testBit_and,hm,he];rfl)

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.least_lane
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.cover_sound
