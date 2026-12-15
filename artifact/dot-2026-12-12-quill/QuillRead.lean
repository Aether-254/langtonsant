import QuillProbe
import CalyxSquare
import OrchidSimple

/-!
# Exact addressable bit test on genuine physical words
-/
namespace LangtonsAnt.Pigment.Quill
open Orchid Calyx Ledger
set_option maxHeartbeats 1000000
variable {xs : List Bool}

theorem writer (xs : List Bool) : Real (write xs) :=
  legal (row 0 0 xs).simple

theorem before (l r : List Bool) (b : Bool) : Real (runup l r b) :=
  legal (approach l r b).simple

theorem next_bit (h : Real xs) : ∃ b, Real (xs++[b]) := by
  obtain ⟨s,t⟩ := Prism.tree_iff.mp h
  refine ⟨readColor s xs.length,Prism.tree_iff.mpr ⟨s,?_⟩⟩
  rw [List.length_append,List.length_singleton,Gloss.tape_succ,t]

theorem blocked (l r : List Bool) : ¬Real (runup l r true++[false]) := by
  intro h
  have v : Real ((write l++[true])++(false::(centre r++[false]))) := by
    simpa only [runup,centre,write_join,write,tile,List.append_assoc,
      List.cons_append,List.nil_append,Bool.not_true] using h
  have w := no_circle (split_real v).2
  rw [circle,List.dropLast_concat,upward] at w
  simp at w

theorem available (l r : List Bool) (b c : Bool) :
    Real (runup l r b++[c]) ↔ b=false ∨ c=true := by
  cases b with
  | false => exact ⟨fun _ => .inl rfl,fun _ => legal (downward l r c)⟩
  | true =>
    cases c with
    | false => simp [blocked]
    | true =>
      obtain ⟨d,h⟩ := next_bit (before l r true)
      cases d
      · exact (blocked l r h).elim
      exact ⟨fun _ => .inr rfl,fun _ => h⟩

theorem identify (l r : List Bool) (b : Bool) :
    Real (write (l++b::r)++test r.length) ↔ b=false := by
  rw [test,←List.append_assoc]
  change Real (runup l r b++[false]) ↔ _
  rw [available]
  simp

theorem row_ink (xs : List Bool) : (write xs).count true=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [write,List.count_append,ih,List.length_cons]
    cases b <;> simp [tile] <;> omega

theorem same_price (xs : List Bool) :
    Prism.span (write xs)=4*xs.length ∧ Prism.dark (write xs)=2*xs.length := by
  have h := simple (row 0 0 xs).simple
  rwa [write_len,row_ink] at h

#print axioms writer
#print axioms before
#print axioms blocked
#print axioms available
#print axioms identify
#print axioms same_price
end LangtonsAnt.Pigment.Quill
