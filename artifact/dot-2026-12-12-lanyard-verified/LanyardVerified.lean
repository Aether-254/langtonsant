import LanyardCost
import LanyardPast
import LanyardFlight
import RiggingVerified

/-!
# Settled tiles in finite physical windows

All statements refer to a single fixed chart and actual high
first-east records. No extrapolation of the gap pattern beyond
an observed block is needed.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem paid (f : FiniteState) : Prices f :=
  prices (Topsail.costs f) (Rigging.no44 f)

theorem ledger (z : Block f r τ x N) (h : Last τ N m) :
    τ 0+28*N+2*misses τ m≤τ N+allowance (cut τ m) N :=
  z.bill (paid f) h

theorem tiles (z : Block f r τ x N) {Q L : Nat}
    (e : τ N+18≤τ 0+28*N+2*Q) (g : 2*((Q+1)*L)+Q+1≤N) :
    ∃ j, cut τ (j+L)≤N ∧ Stretch τ j L :=
  z.stretch (paid f) e g

theorem burst (h : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ {r τ x} {N Q L : Nat}, Block f r τ x N → (K:Int)<Bight.level r (x 0) →
      τ N+8≤τ 0+28*N+2*Q → (Q+1)*(L+1)≤N →
      ∃ i, i+L≤N ∧ Pure τ i L ∧ τ (i+L)=τ i+28*L ∧ X r (x (i+L))≤X r (x i) ∧
        (X r (x (i+L))-X r (x i))%2=0 ∧ Y r (x i)+2*L≤Y r (x (i+L)) := by
  obtain ⟨K,b⟩ := late h
  refine ⟨K,?_⟩
  intro r τ x N Q L z y e g
  obtain ⟨i,w,a⟩ := z.pure (paid f) (b z y) e g
  exact ⟨i,w,a,z.sky w a⟩

#print axioms paid
#print axioms ledger
#print axioms tiles
#print axioms burst
end LangtonsAnt.Pigment.Lanyard
