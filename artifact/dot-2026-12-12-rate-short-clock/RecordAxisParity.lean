import RecordAxisClock

/-!
# A modulo-four constraint when the axis gains width

If a wide interval has record arrivals at both endpoints, the
entire displacement along that axis equals its change of width,
up to sign. Its parity is the parity of half the even elapsed time.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b : Int} {U t q : Nat}

theorem short_reach (s : State) (t n : Nat) :
    (run s t).pos.1-(n:Int)≤(run s (t+n)).pos.1 ∧
    (run s (t+n)).pos.1≤(run s t).pos.1+(n:Int) := by
  have h := Ribbon.travel .east (run s t) n
  rw [←run_add] at h
  simp only [Ribbon.Reach,Ribbon.along,Ribbon.stride] at h
  split at h <;> omega

theorem parity_reach (s : State) (t : Nat) (he : q%2=0) :
    ((run s (t+q)).pos.1-(run s t).pos.1-((q/2:Nat):Int))%2=0 := by
  have h := Ribbon.travel .east (run s t) q
  rw [←run_add] at h
  have he' : Ribbon.stride .east (run s t).dir q=q/2 := by
    unfold Ribbon.stride
    split <;> omega
  rw [he'] at h
  exact h.2.2

theorem side_displacement (hw : q<width s a b t) (h₁ : AtSide s a b t)
    (h₂ : AtSide s a b (t+q)) :
    (run s (t+q)).pos.1-(run s t).pos.1=(rise s a b t q:Int) ∨
    (run s t).pos.1-(run s (t+q)).pos.1=(rise s a b t q:Int) := by
  obtain ⟨i,hi,he⟩ := edge_window (fun t => (run s t).pos.1) b t q
  obtain ⟨j,hj,hg⟩ := edge_window (fun t => -(run s t).pos.1) (-a) t q
  have ht := short_reach s t q
  have he' := short_reach s t i
  have hg' := short_reach s t j
  have hm := edges_mono s a b (Nat.le_add_right t q)
  unfold AtSide at h₁ h₂
  unfold width at hw
  unfold rise width
  rcases h₁ with hx|hx
  · right
    have hz : eastEnd s b (t+q)=eastEnd s b t := by
      exact he.trans (Int.max_eq_left (show (run s (t+i)).pos.1≤eastEnd s b t by omega))
    omega
  left
  have hz : westEnd s a (t+q)=westEnd s a t := by
    have hy : -(run s (t+j)).pos.1 ≤ -westEnd s a t := by omega
    unfold westEnd at hy ⊢
    rw [Int.neg_neg] at hy
    rw [hg,Int.max_eq_left hy]
  omega

theorem AxisClock.mod_four (h : AxisClock s a b U q)
    (ht : U≤t) (he : q%2=0) (hr : 0<rise s a b t q) :
    rise s a b t q%2=q/2%2 := by
  obtain ⟨j,hj,hc,hw⟩ := h.event ht hr
  have hh : newColumn s a b (j+q)=true := (h j (by omega)).trans hc
  have hp := new_on_side hh
  rw [Nat.add_right_comm] at hp
  have hx := side_displacement
    (Nat.lt_of_lt_of_le hw (width_mono _ _ _ (Nat.le_add_right j 1)))
    (new_on_side hc) hp
  have := parity_reach s (j+1) he
  rw [←h.shift ht (by omega : t≤j+1)]
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.short_reach
#print axioms LangtonsAnt.FinitePassage.Span.parity_reach
#print axioms LangtonsAnt.FinitePassage.Span.side_displacement
#print axioms LangtonsAnt.FinitePassage.Span.AxisClock.mod_four
