import HistoryTransfer
import PassageEnclosed

/-!
# Monotonicity and recomputation of historical hulls
-/
namespace LangtonsAnt.FinitePassage.Span.History

def Covers (p q : Box) :=
  (p.a≤q.a ∧ q.b≤p.b) ∧ (p.c≤q.c ∧ q.d≤p.d)

def Legit (s : State) (p : Box) := InkRectangle s p.a p.b p.c p.d

def hull (p q : Box) : Box :=
  ⟨min p.a q.a,max p.b q.b,min p.c q.c,max p.d q.d⟩

variable {s : State} {p q z : Box} {t u : Nat}

theorem Covers.trans (h : Covers p q) (g : Covers q z) : Covers p z := by
  unfold Covers at *;omega

theorem Covers.legit (h : Covers p q) (g : Legit s q) : Legit s p := by
  intro x hx
  have := g x hx
  unfold Covers at h;omega

theorem expands (s : State) (p : Box) (t : Nat) : Covers (fronts s p t) p := by
  dsimp only [Covers,fronts]
  have aux (z : State) (a b : Int) : westEnd z a t≤a ∧ b≤eastEnd z b t := by
    have h₁ := edge_initial (fun n => -(run z n).pos.1) (-a) t
    exact ⟨by unfold westEnd;omega,edge_initial _ _ _⟩
  exact ⟨aux _ _ _,aux _ _ _⟩

theorem growing (s : State) (p : Box) (h : t≤u) :
    Covers (fronts s p u) (fronts s p t) :=
  ⟨edges_mono s _ _ h,edges_mono _ _ _ h⟩

private theorem clamp (x : Nat → Int) {a b : Int} (h : a≤b) (t : Nat) :
    edge x b t=max b (edge x a t) := by
  induction t with
  | zero => rw [edge,edge];omega
  | succ n ih => rw [edge,edge,ih];omega

private theorem clamp_low (s : State) {a b : Int} (h : b≤a) (t : Nat) :
    westEnd s b t=min b (westEnd s a t) := by
  unfold westEnd
  rw [clamp _ (show -a≤-b by omega)]
  omega

theorem rewatch (s : State) (h : Covers p q) (t : Nat) :
    fronts s p t=hull p (fronts s q t) := by
  unfold hull fronts
  dsimp only
  rw [clamp_low _ h.1.1,clamp_low _ h.2.1]
  unfold eastEnd
  rw [clamp _ h.1.2,clamp _ h.2.2]

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.Covers.trans
#print axioms LangtonsAnt.FinitePassage.Span.History.Covers.legit
#print axioms LangtonsAnt.FinitePassage.Span.History.expands
#print axioms LangtonsAnt.FinitePassage.Span.History.growing
#print axioms LangtonsAnt.FinitePassage.Span.History.rewatch
