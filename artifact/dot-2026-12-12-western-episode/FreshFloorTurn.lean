import TwelveTriangle
namespace LangtonsAnt.Twelve

private theorem floor_bits {m : Nat} (hm : m<1024) (he : extMasks.testBit m=true)
    (h0 : m.testBit 0 = false) (h2 : m.testBit 2 = true) :
    m.testBit 1 = true := by
  have checked : (List.range 1024).all (fun m =>
    !extMasks.testBit m || m.testBit 0 || !m.testBit 2 || m.testBit 1) = true := by
    decide +kernel
  simpa [he,h0,h2] using List.all_eq_true.mp checked m (List.mem_range.mpr hm)

private theorem floor_triple {s : State} {X B : Int}
    (h : Admissible X B s)
    (hx : s.pos.1 = X-1) (hy : weight s.pos=B) (hd : s.dir=.west)
    (h0 : s.board s.pos = false) (h2 : s.board (s.pos.1,s.pos.2+1) = true) :
    s.board (s.pos.1-1,s.pos.2+1) = true := by
  obtain ⟨m,hm,ht,hl⟩ := h
  unfold weight at hy
  have hp : localPt X B s.pos = (-1,1) := by simp [localPt];omega
  have hq : localPt X B (s.pos.1,s.pos.2+1) = (-1,2) := by simp [localPt];omega
  have hr : localPt X B (s.pos.1-1,s.pos.2+1) = (-2,2) := by simp [localPt];omega
  rw [hp,hd] at hl
  rw [ht _ (by rw [hp];decide),hp] at h0
  rw [ht _ (by rw [hq];decide),hq] at h2
  rw [ht _ (by rw [hr];decide),hr]
  exact floor_bits hm hl h0 h2

private theorem floor_turn {s : State} {X B : Int}
    (h : Admissible X B s) (hx : s.pos.1=X-1)
    (hy : weight s.pos=B) (hd : s.dir=.west)
    (h₁ : B ≤ weight (step s).pos) (h₃ : B ≤ weight (step (step (step s))).pos) :
    (step (step s)).pos.1=X ∧ weight (step (step s)).pos=B+2 ∧
      (step (step s)).dir=.east := by
  have h0 : s.board s.pos = false := by
    cases hc : s.board s.pos
    · rfl
    · simp [step,hc,hd,turn,Direction.left,move,weight] at h₁
      unfold weight at hy
      omega
  have hu : (step s).dir=.north := by simp [step,hd,h0,turn,Direction.right]
  have hp : (step s).pos=(s.pos.1,s.pos.2+1) := by simp [step,hd,h0,turn,Direction.right,move]
  have hq : (step s).board (step s).pos = s.board (s.pos.1,s.pos.2+1) := by
    rw [hp]
    exact flip_other _ (by intro hf; have := congrArg Prod.snd hf; simp at this;omega)
  cases h2 : s.board (s.pos.1,s.pos.2+1)
  · rw [h2] at hq
    have he : (step (step s)).dir=.east := by
      change turn _ _ = _
      rw [hq,hu];rfl
    have hr : (step (step s)).pos=move (step s).pos .east := by
      change move _ (step (step s)).dir = _
      rw [he]
    refine ⟨?_,?_,he⟩ <;> simp only [hr,hp,weight,move] at hy ⊢ <;> omega
  · have h3 := floor_triple h hx hy hd h0 h2
    rw [h2] at hq
    have hw : (step (step s)).dir=.west := by
      change turn _ _ = _
      rw [hq,hu];rfl
    have hr : (step (step s)).pos=(s.pos.1-1,s.pos.2+1) := by
      change move _ (step (step s)).dir = _
      rw [hw,hp];rfl
    have hc : (step (step s)).board (step (step s)).pos = true := by
      rw [hr]
      change flip _ _ _ = _
      rw [flip_other _ (by rw [hp];simp;omega)]
      change flip _ _ _ = _
      rw [flip_other _ (by intro hf;have := congrArg Prod.snd hf;simp at this;omega),h3]
    change B ≤ weight (move _ (turn _ _)) at h₃
    rw [hc,hw,hr] at h₃
    simp [weight,turn,Direction.left,move] at h₃ hy
    omega

/-- A fresh, aligned west arrival on the floor does not wander farther
west. Provided the floor holds through the next three steps, it has to
return across the very same cut in two steps, at height two. No upper
wall, east escape, periodicity or finite support is assumed. -/
theorem floor_west_returns_two {s : State} {X B : Int} {t : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (hs : ∀ i, i≤t+3 → B ≤ weight (run s i).pos)
    (hpos : (run s t).pos.1=X-1) (hwt : weight (run s t).pos=B)
    (hd : (run s t).dir=.west) :
    (run s (t+2)).pos.1=X ∧ weight (run s (t+2)).pos=B+2 ∧
      (run s (t+2)).dir=.east := by
  have ha : (B+1)%2=axisParity s := by
    rw [←axisParity_run s t]
    simp only [axisParity,hwt,hd,Direction.horizontal,↓reduceIte]
  exact floor_turn (admissible_run hx hw ha (fun i hi => hs i (by omega)))
    hpos hwt hd (hs (t+1) (by omega)) (hs (t+3) (by omega))

#print axioms floor_west_returns_two

end LangtonsAnt.Twelve

