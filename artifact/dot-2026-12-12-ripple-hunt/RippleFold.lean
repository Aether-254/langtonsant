import RippleExact

/-! Paired search is invariant under exchanging the two budgets and
    reflecting and complementing the known table. Equal-budget runs
    therefore only need the eastern first interior move. -/
namespace LangtonsAnt.Ripple.Hunt

def dual (L : Memory) : Memory := L.map fun e => (mirror e.1,!e.2)

theorem peek_dual (p : Point) (L : Memory) :
    peek (mirror p) (dual L)=(peek p L).map (!·) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨q,c⟩ := e
    have he : mirror p=mirror q ↔ p=q :=
      ⟨fun h => by simpa only [twice_mirror] using congrArg mirror h,fun h => congrArg _ h⟩
    by_cases h : p=q <;> simp [dual,peek,he,h] at ih ⊢ <;> first | assumption | rfl

theorem price_dual (p : Point) (c : Bool) :
    price (mirror p) (!c) = !(price p c) := by
  have h := price_flip p (show (!c)≠c by cases c <;> decide)
  revert h
  cases price (mirror p) (!c) <;> cases price p c <;> decide

theorem conjugate (n : Nat) (p : Point) (d : Direction) (L : Memory) (A B : Nat) :
    hunt n (mirror p) (swap d) (dual L) B A=hunt n p d L A B := by
  induction n generalizing p d L A B with
  | zero => rfl
  | succ n ih =>
    have he (c : Bool) (a b : Nat) :
        hunt n (move (mirror p) (turn (!c) (swap d))) (turn (!c) (swap d))
            ((mirror p,!(!c))::dual L) b a =
          hunt n (move p (turn c d)) (turn c d) ((p,!c)::L) a b := by
      rw [swap_turn _ (show c≠(!c) by cases c <;> decide),mirror_move]
      exact ih _ _ ((p,!c)::L) _ _
    cases h : peek p L with
    | some c => simpa only [hunt,peek_dual,h,Option.map_some] using he c A B
    | none =>
      simp only [hunt,peek_dual,h,Option.map_none,
        show price (mirror p) true= !(price p false) from price_dual p false,
        show price (mirror p) false= !(price p true) from price_dual p true,he]
      exact Bool.or_comm _ _

def east (m n : Nat) : Bool :=
  hunt n (1,0) .east [((0,0),true)] (m+1) m

theorem fold (m n : Nat) : seek (m+1) (m+1) (n+1)=east m n := by
  have h : hunt n (-1,0) .west [((0,0),false)] m (m+1)=east m n :=
    conjugate n (1,0) .east [((0,0),true)] (m+1) m
  change (hunt n (-1,0) .west [((0,0),false)] m (m+1) || east m n)=east m n
  rw [h,Bool.or_self]

end LangtonsAnt.Ripple.Hunt
