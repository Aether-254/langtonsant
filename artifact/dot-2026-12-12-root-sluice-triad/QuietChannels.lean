import QuietRays

/-!
# Two exceptions per stripe suffice, one per checker sign

The rare-pair test is equivalent to confining every sufficiently
late black miss at some width on the stripe to a single fixed
point per checker sign. This equality does not constrain the
ordinary hits. Different stripes may have unrelated choices.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Triad
open Loans (High sign)
open BoardTrace (coord)

def Channels (s : State) (b : Bool) (X : Int) :=
  ∃ A W, ∀ c : Int, ∃ p : Point, ∀ j>A, coord b (run s j).pos=X →
    checkerSign (run s j).pos=c → cacheMissBit s W j=true → (run s j).pos=p

variable {s : State} {b up : Bool} {X : Int}

theorem channels : Rare s b X ↔ Channels s b X := by
  constructor
  · rintro ⟨A,W,h⟩
    refine ⟨A,W,?_⟩
    intro c
    by_cases he : ∃ i>A, coord b (run s i).pos=X ∧
        checkerSign (run s i).pos=c ∧ cacheMissBit s W i=true
    · obtain ⟨i,hi,hx,hc,hm⟩ := he
      refine ⟨(run s i).pos,?_⟩
      intro j hj hy hd hn
      apply Classical.byContradiction
      intro ht
      have hh := hd.trans hc.symm
      have hr := Loans.equal_phase (hy.trans hx.symm) hh
      exact h j i hj hi ⟨ht,hy,hx,hh,hr⟩ hn hm
    exact ⟨s.pos,fun j hj hy hd hn => False.elim (he ⟨j,hj,hy,hd,hn⟩)⟩
  · rintro ⟨A,W,h⟩
    refine ⟨A,W,?_⟩
    intro j l hj hl hp hm hn
    obtain ⟨p,ht⟩ := h (checkerSign (run s j).pos)
    exact hp.distinct ((ht j hj hp.left rfl hm).trans
      (ht l hl hp.right hp.checker.symm hn).symm)

theorem stock (hs : FiniteSupport s.board) (hu : High s b up)
    (hg : ∀ R : Int, ∃ X, R<sign up X ∧ Channels s b X) :
    ∀ A K, Scars.Stock s A K := by
  apply Scars.stock
  apply frequent hs hu
  intro R
  obtain ⟨X,hx,hc⟩ := hg R
  exact ⟨X,hx,channels.mpr hc⟩

theorem blocked (hs : FiniteSupport s.board) (hu : High s b up)
    (hn : ¬Scars.Frequent s) :
    ∃ R : Int, ∀ X, R<sign up X → ¬Channels s b X := by
  obtain ⟨R,hr⟩ := many hs hu hn
  refine ⟨R,?_⟩
  intro X hx hg
  obtain ⟨A,W,hh⟩ := channels.mpr hg
  obtain ⟨r,_,ht⟩ := hr X hx
  obtain ⟨j,l,hp,_,_,hj,hl,hm,hq⟩ := ht A W
  exact hh j l hj hl hp hm hq

end LangtonsAnt.BlackCountBound.Sluice.Triad
