import ConeCount

/-!
# A return interval charging forward edges without endpoint losses

Discard through the first query at the root and discard from the last
one onwards. Every forward edge in that quadrant then has at least as many
ports recorded at its far end as at its near end. In particular, propagating current
does not incur a new endpoint error at each site.
-/

namespace LangtonsAnt.RangePower.Root.Cone
open AxialCurrent (port port_axes port_balance incoming opp color_charge)
open DiagonalStrip (visits_le_twice_color_add_one upperColor)
noncomputable section
open scoped Classical

def Ready (s : State) (n : Nat) (q : Point) : Prop :=
  ∃ p, s.pos = move p s.dir ∧ (run s n).pos = p ∧ closed p q

def arm (s : State) (n : Nat) (a : Bool) (q : Point) :=
  port s q (if a then .west else .south) n

variable {A : List Point} {p q : Point} {s : State} {n K : Nat}

private theorem head_step (s : State) (n : Nat) (q : Point) :
    visits s (n+1) q = (if s.pos=q then 1 else 0) + visits (step s) n q := by
  simp only [visits,Mouth.visits_eq]
  rw [Mouth.tally_step]
  by_cases he : s.pos=q <;> simp [he,Nat.add_comm]

private theorem tail_step (s : State) (n : Nat) (q : Point) :
    visits s (n+1) q = visits s n q + if (run s n).pos=q then 1 else 0 := by
  simp only [visits,Mouth.visits_eq]
  rw [Mouth.tally_end]
  by_cases he : (run s n).pos=q <;> simp [he]

private theorem front (h : 0 < visits s n p) :
    ∃ t k, t.pos = move p t.dir ∧ visits s n p = visits t k p + 1 ∧
      ∀ q, visits t k q ≤ visits s n q := by
  induction n generalizing s with
  | zero => simp [visits,DiagonalStrip.visitTimes] at h
  | succ n ih =>
    by_cases hs : s.pos=p
    · refine ⟨step s,n,by rw [←hs];rfl,?_,?_⟩
      · rw [head_step,ite_eq_left hs];omega
      · intro q;rw [head_step];omega
    · rw [head_step,ite_eq_right hs,Nat.zero_add] at h
      obtain ⟨t,k,ht,hv,hq⟩ := ih h
      refine ⟨t,k,ht,?_,?_⟩
      · rw [head_step,ite_eq_right hs,Nat.zero_add,hv]
      · intro q;rw [head_step];have := hq q;omega

private theorem back (h : 0 < visits s n p) :
    ∃ k, (run s k).pos=p ∧ visits s n p = visits s k p + 1 ∧
      ∀ q, visits s k q ≤ visits s n q := by
  induction n with
  | zero => simp [visits,DiagonalStrip.visitTimes] at h
  | succ n ih =>
    by_cases hs : (run s n).pos=p
    · refine ⟨n,hs,?_,?_⟩
      · rw [tail_step,ite_eq_left hs]
      · intro q;rw [tail_step];omega
    · rw [tail_step,ite_eq_right hs,Nat.add_zero] at h
      obtain ⟨k,ht,hv,hq⟩ := ih h
      refine ⟨k,ht,?_,?_⟩
      · rw [tail_step,ite_eq_right hs,Nat.add_zero,hv]
      · intro q;rw [tail_step];have := hq q;omega

theorem trim (g : Patch.Guard s n A K) (h : 2 ≤ visits s n p) :
    ∃ t k, Ready t k p ∧ Patch.Guard t k A K ∧ visits s n p = visits t k p + 2 := by
  obtain ⟨t,m,ht,he,ho⟩ := front (show 0<visits s n p by omega)
  obtain ⟨k,hk,hv,hq⟩ := back (show 0<visits t m p by omega)
  exact ⟨t,k,⟨p,ht,hk,by simp [closed]⟩,
    fun q hr => Nat.le_trans (hq q) (Nat.le_trans (ho q) (g q hr)),by omega⟩

theorem Ready.advance (h : Ready s n q) (a : Bool) : Ready s n (push a q) := by
  obtain ⟨p,h₁,h₂,h₃⟩ := h
  refine ⟨p,h₁,h₂,?_⟩
  cases a <;> simp [closed,push] at h₃ ⊢ <;> omega

theorem Ready.bridge (h : Ready s n q) (d : Direction)
    (hd : d=.east ∨ d=.north) :
    port s q d n ≤ port s (move q d) (opp d) n := by
  obtain ⟨p,h₁,h₂,h₃⟩ := h
  have he := port_balance s q d n
  have hn : incoming q d s = 0 := by
    unfold incoming
    split
    · rename_i hu
      rw [hu.2] at h₁
      rcases hd with rfl | rfl <;> simp [closed,opp,move,hu.1,Prod.ext_iff] at h₁ h₃ <;> omega
    · rfl
  have hm : incoming (move q d) (opp d) (run s n) = 0 := by
    unfold incoming
    rw [h₂]
    rcases hd with rfl | rfl <;> simp [closed,move,Prod.ext_iff] at h₃ ⊢ <;>
      omega
  omega

theorem arm_le (s : State) (n : Nat) (q : Point) (a : Bool) :
    arm s n a q ≤ visits s n q := by
  have := port_axes s q n
  cases a <;> simp only [visits,arm,Bool.false_eq_true,↓reduceIte] <;> omega

theorem Ready.root (h : Ready s n q) :
    visits s n q ≤ 2*arm s n true (push true q) + 2*arm s n false (push false q)+1 := by
  have hv := visits_le_twice_color_add_one s q (!upperColor s q) n
  have hc := color_charge s q n
  have he : port s q .east n ≤ arm s n true (push true q) := h.bridge .east (Or.inl rfl)
  have hn : port s q .north n ≤ arm s n false (push false q) := h.bridge .north (Or.inr rfl)
  unfold visits
  omega

theorem Ready.cross (h : Ready s n q) (a : Bool) :
    arm s n a q ≤ arm s n a (push a q) + 2*arm s n (!a) (push (!a) q) + 1 := by
  have hv := visits_le_twice_color_add_one s q (!upperColor s q) n
  have hc := color_charge s q n
  have ha := port_axes s q n
  have he : port s q .east n ≤ arm s n true (push true q) := h.bridge .east (Or.inl rfl)
  have hn : port s q .north n ≤ arm s n false (push false q) := h.bridge .north (Or.inr rfl)
  cases a <;> simp [arm] at he hn ⊢ <;> omega

end
end LangtonsAnt.RangePower.Root.Cone
