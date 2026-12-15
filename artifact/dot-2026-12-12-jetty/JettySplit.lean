import JettyCheck

/-!
# Independent kernel obligations for a bounded search

An imported ticket can cut a branch only if all fields of the
indexed state match a previously proved theorem. This avoids a
single large reduction and does not trust the choice of splits.
-/
namespace LangtonsAnt.Pigment.Jetty
set_option maxHeartbeats 800000

structure Ticket where
  n : Nat
  q : Nat
  d : Direction
  seen : Nat
  ink : Nat
  c : Nat
  deriving DecidableEq

def Proven (a : Ticket) : Prop := check a.n a.q a.d a.seen a.ink a.c=true

def Valid (A : List Ticket) := ∀ a∈A, Proven a

theorem empty : Valid [] := by simp [Valid]

theorem attach {A : List Ticket} {a : Ticket} (h : Proven a) (l : Valid A) :
    Valid (a::A) := by
  intro w e
  rcases List.mem_cons.mp e with rfl|b
  · exact h
  exact l _ b

def block (A : List Ticket) : Nat → Nat → Direction → Nat → Nat → Nat → Bool
  | 0,q,_,_,_,_ => q%20==0
  | n+1,q,u,seen,ink,c =>
    q%20==0 ||
    (decide (800≤n+1) && decide (Ticket.mk (n+1) q u seen ink c∈A)) ||
      (decide (q%20<19) && decide (20≤q) &&
        (let w := seen ||| 2^q
         let a := turn (ink.testBit q) u
         let b := turn true u
         block A n (hop q a) a w (ink ^^^ 2^q) c &&
           (c==0 || seen.testBit q ||
             block A n (hop q b) b w ink (c-1))))

theorem block_sound {A : List Ticket} {n q seen ink c : Nat} {u : Direction}
    (b : Valid A) (a : block A n q u seen ink c=true) :
    check n q u seen ink c=true := by
  induction n generalizing q u seen ink c with
  | zero => simpa only [check,block] using a
  | succ n ih =>
    simp only [block,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
    rcases a with (e|⟨_,r⟩)|⟨d,p,j⟩
    · simp [check,e]
    · exact b _ r
    · simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      exact .inr ⟨d,ih p,j.imp_right ih⟩

theorem certify {A : List Ticket} {p : Ticket} (v : Valid A)
    (e : block A p.n p.q p.d p.seen p.ink p.c=true) : Proven p :=
  block_sound v e

#print axioms attach
#print axioms block_sound
#print axioms certify
end LangtonsAnt.Pigment.Jetty
