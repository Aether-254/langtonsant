import BasinGridSlab

/-!
# First turns at signed corners

The signed ordinate is y or −y. A low point with no site immediately
below or west has exactly one possible white corner. A high point
without a north or east neighbor has the opposite white corner and
the *same* checkerboard tag. We refer to both neighboring positions
of the first actual visit, never to the order of a hypothetical path.
-/
namespace LangtonsAnt.Basin.Cone
open Grid

def Thin (s : State) (w : Int) :=
  ∀ ⦃x y z⦄, Seen s x y → Seen s x z → z≤y+w

def Mark (s : State) (q : Bool) (x y : Int) :=
  axisParity s=(x+sign q y+(if q then 0 else 1))%2

def Corner (s : State) (q : Bool) (x y : Int) :=
  (¬At s q x (y-1) ∧ ¬At s q (x-1) y) ∨
  (¬At s q x (y+1) ∧ ¬At s q (x+1) y)

def Reach (s : State) (A : Int) (q : Bool) :=
  ∀ ⦃x y⦄, A≤x → At s q (x+1) y → ∃ t, At s q x t ∧ t≤y+2

variable {s : State} {A x y z w : Int} {q : Bool}

theorem Thin.signed (h : Thin s w) (h₁ : At s q x y) (h₂ : At s q x z) : z≤y+w := by
  cases q
  · exact h h₁ h₂
  · have hh : -y≤ -z+w := h h₂ h₁
    omega

theorem first (hp : At s q x y) (hs : s.pos.1<x) (hc : Clear s x) :
    ∃ t, 0<t ∧ (run s t).pos=(x,sign q y) ∧ (run s t).board (run s t).pos=false := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨t,ht,hm⟩ := exists_first_nat (fun k => (run s k).pos=(x,sign q y)) ⟨i,hi⟩
  have hz : t≠0 := by intro h;rw [h,run_zero] at ht;rw [ht] at hs;exact Int.lt_irrefl _ hs
  have hf : Ripple.Fibre.Fresh s t := fun j hj he => hm j hj (he.trans ht)
  refine ⟨t,by omega,ht,?_⟩
  change readColor s t=false
  rw [Oblique.Clock.Ink.First.ink hf]
  exact hc _ (by rw [ht];exact Int.le_refl _)

theorem marked (hp : At s q x y) (hs : s.pos.1<x) (hc : Clear s x)
    (h : Corner s q x y) : Mark s q x y := by
  obtain ⟨t,ht,he,hw⟩ := first hp hs hc
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  let d := (run s (i+1)).dir
  have hin : move (run s i).pos d=(x,sign q y) := he
  have hout : (run s (i+1+1)).pos=move (x,sign q y) d.right := by
    change move (run s (i+1)).pos (turn ((run s (i+1)).board (run s (i+1)).pos) d)=_
    rw [hw,he];rfl
  have hh : (x+sign q y+(if d.horizontal then 1 else 0))%2=axisParity s := by
    have := axisParity_run s (i+1)
    rw [axisParity,he] at this
    exact this
  have hp' (a b : Int) (h : ¬At s q a b) :
      (run s i).pos≠(a,sign q b) ∧ (run s (i+1+1)).pos≠(a,sign q b) :=
    ⟨fun e => h ⟨i,e⟩,fun e => h ⟨i+1+1,e⟩⟩
  rcases h with ⟨hv,hu⟩|⟨hv,hu⟩ <;>
    have h₁ := hp' _ _ hv <;> have h₂ := hp' _ _ hu <;>
    rw [hout] at h₁ h₂ <;>
    cases q <;> cases hd : d <;>
      simp [hd,Mark,sign,Direction.horizontal,Direction.right,move,Prod.ext_iff] at h₁ h₂ hh hin ⊢ <;>
      omega

end LangtonsAnt.Basin.Cone
