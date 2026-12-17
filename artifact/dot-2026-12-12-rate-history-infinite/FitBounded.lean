import FitInfinite

/-!
# Bounded forced arrivals are exactly finite suppression
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

/-- A uniform upper bound on the signed levels required by all
zeros that suppress baseline marks. -/
def Bounded (s : State) (z : Box) (off : Nat → Bool) : Prop :=
  ∃ K : Int, ∀ i, off i=true → bit s z i=true → entry s i≤K

def ceiling (p : Box) : Int := max (max (-p.a) p.b) (max (-p.c) p.d)

variable {s : State} {z p : Box} {off on : Nat → Bool}

theorem wall_ceiling (p : Box) (d : Direction) : wall p d≤ceiling p := by
  cases d <;> dsimp only [wall,ceiling] <;> omega

theorem bounded_iff : Bounded s z off ↔ ∃ N, Spent s z off N := by
  constructor
  · rintro ⟨K,hK⟩
    let q : Box := ⟨-K,K,-K,K⟩
    let p := hull z q
    have h : Covers p z ∧ Covers p q := Grid.covers_hull.mp (Grid.covers_self p)
    apply finite_pressure (p:=p) z
    intro i hi
    apply (erase s h.1 i).mpr
    intro hb
    have hk := covers_iff.mp h.2 (side s i)
    have he : wall q (side s i)=K := by cases side s i <;> simp [wall,q]
    rw [he] at hk
    exact Int.le_trans (hK i hi hb) hk
  rintro ⟨N,h⟩
  let p := pad s z (ask off N)
  have hs := h.zeroes.mp (Grid.covers_self p)
  refine ⟨ceiling p,fun i hi hb => ?_⟩
  exact Int.le_trans ((erase s hs.1 i).mp (hs.2 i hi) hb) (wall_ceiling p _)

theorem bounded_global : Global s z off on ↔ Local s z off on ∧ Bounded s z off := by
  rw [global_iff,bounded_iff]

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.wall_ceiling
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.bounded_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.bounded_global
