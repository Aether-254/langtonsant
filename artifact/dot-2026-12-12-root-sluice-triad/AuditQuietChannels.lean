import QuietChannels

namespace LangtonsAnt.BlackCountBound.Sluice.Triad

example (s : State) (b up : Bool) (X : Int) (h : Loans.High s b up)
    (hf : Loans.Fresh s b X) (hx : Loans.axis s b up 0<Loans.sign up X) :
    ∃ r<4, Rich s b X r ∧ Outcome s b X r :=
  stripe h hf hx

example (s : State) : ∃ b up, Loans.High s b up :=
  unbounded s

example (s : State) (hs : FiniteSupport s.board) (hn : ¬Scars.Growth s) :
    (∃ b up, Loans.High s b up) ∧ ∀ b up, Loans.High s b up → Many s b up :=
  every hs hn

example (s : State) (b up : Bool) (hs : FiniteSupport s.board) (hu : Loans.High s b up)
    (h : ∀ R : Int, ∃ X, R<Loans.sign up X ∧ Channels s b X) :
    ∀ A K, Scars.Stock s A K :=
  stock hs hu h

example (s : State) (b : Bool) (X : Int) : Rare s b X ↔ Channels s b X :=
  channels

example (s : State) (hs : FiniteSupport s.board) :
    (∀ A K, Scars.Stock s A K) ∨
    ((∃ b up, Loans.High s b up) ∧ ∀ b up, Loans.High s b up → Many s b up) :=
  alternative hs

#print axioms expires
#print axioms repay
#print axioms tick
#print axioms even
#print axioms checker
#print axioms different
#print axioms twin_of
#print axioms single_of
#print axioms smaller
#print axioms select
#print axioms paired
#print axioms incoming
#print axioms trichotomy
#print axioms stripe
#print axioms ray
#print axioms contrary
#print axioms low
#print axioms weaker
#print axioms miss
#print axioms locked
#print axioms one
#print axioms barrier
#print axioms frequent
#print axioms grows
#print axioms inside
#print axioms unbounded
#print axioms many
#print axioms every
#print axioms alternative
#print axioms guarded
#print axioms channels
#print axioms stock
#print axioms blocked

end LangtonsAnt.BlackCountBound.Sluice.Triad
