import CornerTrail

/-!
# A parametric passage from wide train obstruction to arbitrary initial ink
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

variable {v : View} {m t q n : Nat}

private theorem orient (hl : v.Legit) (hw : v.Broad t q) (p : v.Gaps t q n) :
    ∃ w : View, w.Legit ∧ w.Broad t q ∧ w.Gaps t q n ∧ w.facing t=.east := by
  cases hd : v.facing t with
  | east => exact ⟨v,hl,hw,p,hd⟩
  | north => exact ⟨v.yaw,v.yaw_legit hl,v.yaw_broad hw,p.yaw,by rw [View.yaw_facing,hd];rfl⟩
  | west => exact ⟨v.yaw.yaw,v.yaw.yaw_legit (v.yaw_legit hl),
      v.yaw.yaw_broad (v.yaw_broad hw),p.yaw.yaw,
      by rw [View.yaw_facing,View.yaw_facing,hd];rfl⟩
  | south => exact ⟨v.yaw.yaw.yaw,v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)),
      v.yaw.yaw.yaw_broad (v.yaw.yaw_broad (v.yaw_broad hw)),p.yaw.yaw.yaw,
      by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,hd];rfl⟩

theorem normalize (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+2)) :
    ∃ s X Y, Trail m false s X Y (n+1) := by
  obtain ⟨w,hl,hw,p,hd⟩ := orient hl hw p
  have hh := w.odd_shift t (q:=delay m) (by unfold delay;omega)
  rw [hd] at hh
  have hor (d : Direction) (hh : d.horizontal=false) : d=.south ∨ d=.north := by
    cases d <;> simp [Direction.horizontal] at *
  rcases hor _ hh with he|he
  · exact ⟨_,_,_,trail hl hw p.short (b:=false) hd he⟩
  have hp := p.tail.tail.first
  rw [show t+delay m+delay m=t+2*delay m by omega] at hp
  have hx := w.same_east hw p.first hp hd
  exact ⟨_,_,_,trail (w.yaw_legit hl) (w.yaw_broad (w.broad_mono hw (Nat.le_add_right _ _)))
    p.tail.yaw (b:=false) (by rw [View.yaw_facing,he];rfl)
    (by rw [View.yaw_facing,show t+delay m+delay m=t+2*delay m by omega,hx];rfl)⟩

def Barrier (m k : Nat) := ∀ (s : State) (X Y : Int), ¬Trail m false s X Y k

private theorem grow (ho : q%2=1) (p : v.Gaps t q (n+2)) :
    v.spanX t+1≤v.spanX (t+q+q) := by
  by_cases hd : (v.facing t).horizontal=true
  · rw [←v.progress_step p.first hd];apply View.span_mono;omega
  have he : (v.facing (t+q)).horizontal=true := by
    rw [v.odd_shift t ho,Bool.eq_false_iff.mpr hd];rfl
  have h₀ := v.span_mono (show t≤t+q by omega)
  have h₁ := v.span_mono (show t+q+1≤t+q+q by omega)
  have h₂ := v.progress_step p.tail.first he
  omega

theorem Barrier.finite {r : Nat} (h : Barrier m (n+1))
    (hl : v.Legit) (hx : delay m≤v.spanX t+r) (hy : delay m≤v.yaw.spanX t+r)
    (p : v.Gaps t (delay m) (2*r+(n+2))) : False := by
  induction r generalizing t with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add] at p
    obtain ⟨s,X,Y,ht⟩ := normalize hl ⟨hx,hy⟩ p
    exact h s X Y ht
  | succ r ih =>
    rw [show 2*(r+1)+(n+2)=(2*r+(n+2))+2 by omega] at p
    have hw : delay m%2=1 := by unfold delay;omega
    have hx' := grow hw p
    have hy' := grow hw p.yaw
    exact ih (t:=t+delay m+delay m) (by omega) (by omega) p.tail.tail

theorem Barrier.exclusion (h : Barrier m (n+1))
    (hl : v.Legit) (p : v.Gaps t (delay m) (2*delay m+(n+2))) : False :=
  h.finite hl (by omega) (by omega) p

theorem Barrier.minimum27 (h : Barrier 12 (n+1)) {s : State} {a b c d : Int}
    (hc : Span.SignalCycle s a b c d t q) (hs : Span.InkRectangle s a b c d)
    (hq : 25≤q) : 27≤q := by
  by_cases he : q%2=0
  · have := hc.even_lower hs (by omega) he;omega
  by_cases hu : q=25
  · subst q
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (hc.positive (by omega) (Nat.le_refl t))
    have hm := (List.mem_filter.mp hj).2
    have hg := hc.gaps hs (by decide) (by decide) (Nat.le_add_right t j) hm (2*delay 12+(n+2))
    exact (h.exclusion (v:=⟨s,a,b,c,d⟩) hs hg).elim
  omega

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.normalize
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Barrier.finite
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Barrier.exclusion
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Barrier.minimum27
