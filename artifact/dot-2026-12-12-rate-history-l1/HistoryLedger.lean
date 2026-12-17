import HistoryAxis

/-!
# Exact payment for a mismatched untagged departure bit
-/
namespace LangtonsAnt.FinitePassage.Span.History

/-- Four supplied historical thresholds, allowed to be arbitrary.
    The running fronts include the starting position automatically. -/
structure Box where
  a : Int
  b : Int
  c : Int
  d : Int

def gap (p q : Box) : Nat := apart p.a p.b q.a q.b + apart p.c p.d q.c q.d

def fronts (s : State) (p : Box) (t : Nat) : Box :=
  ⟨westEnd s p.a t,eastEnd s p.b t,
    westEnd (rotateState .east s) p.c t,eastEnd (rotateState .east s) p.d t⟩

def distance (s : State) (p q : Box) (t : Nat) : Nat :=
  gap (fronts s p t) (fronts s q t)

def bit (s : State) (p : Box) := record s p.a p.b p.c p.d

theorem fronts_zero (s : State) (p : Box) :
    fronts s p 0 = ⟨min p.a s.pos.1,max p.b s.pos.1,min p.c s.pos.2,max p.d s.pos.2⟩ := by
  have h₁ : westEnd s p.a 0=min p.a s.pos.1 := by
    change -max (-p.a) (-s.pos.1)=_;omega
  have h₂ : westEnd (rotateState .east s) p.c 0=min p.c s.pos.2 := by
    change -max (-p.c) (-s.pos.2)=_;omega
  rw [fronts,h₁,h₂]
  rfl

theorem initial (s : State) (p q : Box) : distance s p q 0≤gap p q := by
  rw [distance,fronts_zero,fronts_zero]
  have h₁ (a b x : Int) : (min a x-min b x).natAbs≤(a-b).natAbs := by omega
  have h₂ (a b x : Int) : (max a x-max b x).natAbs≤(a-b).natAbs := by omega
  exact Nat.add_le_add (Nat.add_le_add (h₁ _ _ _) (h₂ _ _ _))
    (Nat.add_le_add (h₁ _ _ _) (h₂ _ _ _))

theorem charged (s : State) (p q : Box) (t : Nat) :
    charge (bit s p t) (bit s q t) =
      charge (newColumn s p.a p.b t) (newColumn s q.a q.b t) +
      charge (newColumn (rotateState .east s) p.c p.d t)
        (newColumn (rotateState .east s) q.c q.d t) := by
  rcases resting s t with h|h <;> simp [bit,record,h,charge]

theorem payment (s : State) (p q : Box) (t : Nat) :
    distance s p q t=distance s p q (t+1)+charge (bit s p t) (bit s q t) := by
  let y := rotateState .east s
  change axis s p.a p.b q.a q.b t+axis y p.c p.d q.c q.d t =
    axis s p.a p.b q.a q.b (t+1)+axis y p.c p.d q.c q.d (t+1)+_
  rw [axis_step s _ _ _ _ t,axis_step y _ _ _ _ t,charged]
  dsimp only [y]
  omega

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.fronts_zero
#print axioms LangtonsAnt.FinitePassage.Span.History.initial
#print axioms LangtonsAnt.FinitePassage.Span.History.charged
#print axioms LangtonsAnt.FinitePassage.Span.History.payment
