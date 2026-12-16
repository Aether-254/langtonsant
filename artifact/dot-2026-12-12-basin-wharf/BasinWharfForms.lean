import BasinWharfCross

/-!
# Exhaustive edge alternatives at the third new column

The encounters of the cut at X are actual adjacent poses. The first
entry fixes their parity. In the two branches only the height at the
next eastern launch is split on, not the trace west of the cut.
-/
namespace LangtonsAnt.Basin.Wharf
open Cape.Channel

variable {s : State} {N t : Nat} {X Y : Int}

theorem form (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1)
    (hf : Spray.First s X t) (ht : t≤N) (hc : Fresh s N X (run s t).pos.2) :
    Form s N X (run s t).pos.2 := by
  have h₀ := initial hs hf ht hc
  have hi := first_entry hs hf
  have h₁ := first h₀ he
  refine ⟨east he ht hi,?_,?_⟩
  · exact west he (by omega) h₁
  obtain ⟨j,hj,hj',pj⟩ := h₁.trip (by omega) he
  have e₂ := hj'.back
  have f₂ := pj.frame hj e₂
  by_cases hs₂ : (run s j).pos.2=(run s t).pos.2
  · rw [hs₂,Int.sub_self] at f₂
    have h₂ := second f₂ he
    refine .inr ⟨west he (by omega) h₂,?_⟩
    obtain ⟨k,hk,hk',pk⟩ := h₂.trip (by omega) he
    have e₃ := hk'.back
    by_cases hs₃ : (run s k).pos.2=(run s t).pos.2
    · have f₃ := pk.frame hk e₃
      rw [hs₃,Int.sub_self] at f₃
      obtain ⟨_,h₃⟩ := third f₃ he
      exact .inr (west he (by omega) h₃)
    exact .inl ⟨_,separate hi e₃ hs₃,east he hk e₃⟩
  have ha := separate hi e₂ hs₂
  refine .inl ⟨_,ha,east he hj e₂,?_⟩
  have hh := other he f₂ (by unfold Split at ha;omega)
  rwa [show (run s t).pos.2+((run s j).pos.2-(run s t).pos.2)-1=(run s j).pos.2-1 by omega] at hh

def Clear (s : State) (N : Nat) (X : Int) : Prop :=
  ∀ x y, X≤x → x<X+3 → Hit s N x y → s.board (x,y)=false

theorem Clear.fresh (h : Clear s N X) : Fresh s N X Y := by
  intro p hp hv
  have := hp.x
  exact h _ _ (by omega) (by omega) hv

theorem launch (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1) (hc : Clear s N X) :
    ∃ t, t<N ∧ Spray.First s X t ∧ Form s N X (run s t).pos.2 := by
  obtain ⟨t,ht,hf⟩ := Spray.crossing hs (by omega : X≤(run s N).pos.1)
  have hlt : t≠N := by intro h;rw [h] at hf;have := hf.1;omega
  exact ⟨t,by omega,hf,form hs he hf ht hc.fresh⟩

end LangtonsAnt.Basin.Wharf
