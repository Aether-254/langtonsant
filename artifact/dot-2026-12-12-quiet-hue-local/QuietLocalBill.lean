import QuietLocalSlots

/-!
# Exact local endpoint accounting

A disagreement between the endpoint boards spends one unit;
an equal pair spends two or zero according to its common mark.
The unused part of the slot budget is twice the number of
queried sites unmarked at both endpoints.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open HueMarks (Word cost mask)
open HuePair (parity combine)

def matching (x : Bool) : Word → Word → Nat
  | b::u,c::v => matching x u v+(if b=x ∧ c=x then 1 else 0)
  | _,_ => 0

def common (s : State) (a n : Nat) (x : Bool) :=
  matching x (mask s a n false) (mask s a n true)

variable {u p : Word} {s : State} {a n k : Nat}

theorem tally (h : u.length=p.length) :
    u.count true+(combine u p).count true=p.count true+2*matching true u (combine u p) ∧
      matching true u (combine u p)+matching false u (combine u p)=p.count false := by
  induction p generalizing u with
  | nil => cases u <;> simp [matching,combine] at *
  | cons x p ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      have hh := ih (u:=u) (by simpa using h)
      cases x <;> cases b <;> simp [HuePair.merge,matching] <;> omega

theorem aligned (s : State) (a n : Nat) :
    (mask s a n false).length=(parity (tape s a n)).length := by
  rw [HueMarks.length,HuePair.width,span_eq,Pigment.Prism.length]
  rfl

theorem mates (s : State) (a n : Nat) :
    combine (mask s a n false) (parity (tape s a n))=mask s a n true :=
  HuePair.coupled (HueMirror.recovered _ _) (valid s a n)

theorem ledger (s : State) (a n : Nat) :
    bill s a n=cost (run s a) n+2*common s a n true ∧
      bill s a n+2*common s a n false=slots s a n := by
  have h := tally (aligned s a n)
  rw [mates,jumps] at h
  have hh := parts s a n
  rw [marked,common,common,slots]
  omega

theorem bounds (s : State) (a n : Nat) :
    cost (run s a) n≤bill s a n ∧ bill s a n≤slots s a n := by
  have := ledger s a n
  omega

theorem accepted :
    mask s a n false∈HuePair.labels (parity (tape s a n)) k ↔ bill s a n≤k := by
  rw [HuePair.admissible,marked,mates,and_iff_right (aligned s a n)]

theorem budget :
    bill s a n≤k ↔ cost s a+cost s (a+n)≤k+2*rebate s a n := by
  have := refund s a n
  omega

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
