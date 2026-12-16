import BasinCapeElbow

/-!
# The exceptional visit is a paired return

For the lower sign the two cut crossings run west at height y+3
and east at y+4. For the upper sign they run west at signed height
y+4 and east at y+3. These four poses are consecutive, including
the two white turns in the western column. There is at most one
such exceptional visit, and it need never occur.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

def Bounce (s : State) (q : Bool) (X y : Int) : Prop :=
  ∀ i, (run s i).pos=(X-1,sign q (y+3)) →
    ∃ k, i=k+(if q then 2 else 1) ∧
      (run s k).pos=(X,sign q (y+if q then 4 else 3)) ∧
      (run s (k+1)).pos=(X-1,sign q (y+if q then 4 else 3)) ∧
      (run s (k+2)).pos=(X-1,sign q (y+if q then 3 else 4)) ∧
      (run s (k+3)).pos=(X,sign q (y+if q then 3 else 4)) ∧
      readColor s (k+1)=false ∧ readColor s (k+2)=false

variable {s : State} {q : Bool} {x a X y : Int}

theorem Breach.bounce (h : Breach s q x a X y) (ht : Thin s 9) : Bounce s q X y := by
  intro i hi
  have hp : At s q (X-1) (y+3) := ⟨i,hi⟩
  have := h.advance ht hp
  have hs : s.pos.1<X-1 := by have := h.side;omega
  have hc : Clear s (X-1) := fun p hp => h.blank _ (by omega)
  have hl : ¬At s q (X-1) (y+3-1) := fun hu => by have := h.west ht _ hu;omega
  have hw : ¬At s q (X-1-1) (y+3) := by
    rw [show X-1-1=X-2 by omega]
    exact fun hu => by have := h.next ht hp _ hu;omega
  have hm := marked hp hs hc (.inl ⟨hl,hw⟩)
  have positive (t z) (he : (run s t).pos=(X-1,sign q z)) : 0<t := by
    apply Nat.pos_of_ne_zero
    intro he'
    rw [he',run_zero] at he
    rw [he] at hs
    exact Int.lt_irrefl _ hs
  have hi' := positive _ _ hi
  have white : readColor s i=false := by
    obtain ⟨j,_,hj,hc'⟩ := first hp hs hc
    rw [h.one ht _ _ hi hj]
    exact hc'
  obtain ⟨he,hv⟩ := legs hi' hi hm hl hw
  have hv' := positive _ _ hv
  have hw' : Once s q (X-1-1) (y+3+1) := by
    rw [show X-1-1=X-2 by omega,show y+3+1=y+4 by omega]
    exact h.two ht hp
  obtain ⟨hit,out⟩ := elbow hs hc hm (h.one ht) hw' hv' hv
    (by rw [show arm q (leg q i)=i by cases q <;> simp [arm,leg] <;> omega];exact hi)
  rw [show X-1+1=X by omega] at he out
  rw [show y+3+1=y+4 by omega] at hv out
  cases q
  · simp only [arm,leg,Bool.false_eq_true,ite_false] at he hv hit out ⊢
    refine ⟨i-1,by omega,he,?_⟩
    rw [show i-1+1=i by omega,show i-1+2=i+1 by omega,show i-1+3=i+1+1 by omega]
    exact ⟨hi,hv,out,white,hit⟩
  simp only [arm,leg,ite_true] at he hv hv' hit out ⊢
  refine ⟨i-2,by omega,?_,?_⟩
  · rw [show i-2=i-1-1 by omega];exact out
  rw [show i-2+1=i-1 by omega,show i-2+2=i by omega,show i-2+3=i+1 by omega]
  exact ⟨hv,hi,he,hit,white⟩

end LangtonsAnt.Basin.Cape
