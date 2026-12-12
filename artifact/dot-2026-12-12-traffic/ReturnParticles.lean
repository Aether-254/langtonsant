import ReturnRows

/-!
# The checkerboard particle field

Label sites with vertical arrival axis by their color bit and the others
by its complement, correcting a pending horizontal arrival at the head.
Then a vertical step changes nothing in this field. A horizontal step
toggles the particles on exactly the traversed edge. On an exposed top
boundary the only possible horizontal update is 01 → 10.
-/
namespace LangtonsAnt.Returns

def bit (b : Bool) : Int := if b then 1 else 0

def particle (s : State) (p : Point) : Int :=
  if s.pos = p ∨ axisParity s = weight p % 2 then bit (s.board p)
  else 1-bit (s.board p)

theorem particle_bit (s : State) (p : Point) : particle s p = 0 ∨ particle s p = 1 := by
  unfold particle bit
  split <;> split <;> omega

theorem particle_head (s : State) : particle s s.pos = bit (s.board s.pos) := by simp [particle]

theorem axis_here (s : State) :
    axisParity s = weight s.pos % 2 ↔ s.dir.horizontal = false := by
  unfold axisParity
  cases h : s.dir.horizontal <;> simp <;> omega

theorem axis_turn (s : State) : (step s).dir.horizontal = !s.dir.horizontal := by
  change (turn _ s.dir).horizontal = _
  cases s.dir <;> cases s.board s.pos <;> rfl

theorem step_away (s : State) : (step s).pos ≠ s.pos := by
  change move s.pos (step s).dir ≠ _
  cases (step s).dir <;> simp [move,Prod.ext_iff] <;> omega

theorem particle_off (s : State) {p : Point} (h₀ : s.pos ≠ p) (h₁ : (step s).pos ≠ p) :
    particle (step s) p = particle s p := by
  have hb : (step s).board p = s.board p := flip_other _ (Ne.symm h₀)
  simp only [particle,h₀,h₁,hb,axisParity_step]

theorem particle_source (s : State) :
    particle (step s) s.pos =
      if (step s).dir.horizontal then 1-particle s s.pos else particle s s.pos := by
  have hb : (step s).board s.pos = !(s.board s.pos) := flip_same _ _
  rw [particle_head,axis_turn]
  unfold particle
  rw [hb,axisParity_step]
  simp only [step_away,false_or,axis_here]
  cases s.dir.horizontal <;> cases s.board s.pos <;> rfl

theorem particle_target (s : State) :
    particle (step s) (step s).pos =
      if (step s).dir.horizontal then 1-particle s (step s).pos else particle s (step s).pos := by
  have hb : (step s).board (step s).pos = s.board (step s).pos := flip_other _ (step_away s)
  rw [particle_head,hb]
  unfold particle
  rw [← axisParity_step s]
  simp only [Ne.symm (step_away s),false_or,axis_here]
  cases (step s).dir.horizontal <;> cases s.board (step s).pos <;> rfl

theorem vertical_static {s : State} (h : (step s).dir.horizontal = false) (p : Point) :
    particle (step s) p = particle s p := by
  by_cases hp : s.pos = p
  · rw [← hp,particle_source,h];rfl
  by_cases hp' : (step s).pos = p
  · rw [← hp',particle_target,h];rfl
  exact particle_off s hp hp'

def Traverses (s : State) (x y : Int) : Prop :=
  (s.pos = (x,y) ∧ (step s).pos = (x+1,y)) ∨
  (s.pos = (x+1,y) ∧ (step s).pos = (x,y))

/-- The two head positions exchanged a particle from right to left. -/
def LeftSwap (s : State) (x y : Int) : Prop :=
  particle s (x,y) = 0 ∧ particle s (x+1,y) = 1 ∧
    particle (step s) (x,y) = 1 ∧ particle (step s) (x+1,y) = 0

private theorem east_pair {s : State} {x y : Int}
    (hp : s.pos = (x,y)) (hq : (step s).pos = (x+1,y)) (hd : s.dir = .north)
    (he : (step (step s)).pos ≠ (x+1,y+1)) : LeftSwap s x y := by
  have hc : s.board s.pos = false := by
    cases h : s.board s.pos
    · rfl
    · change move s.pos (turn (s.board s.pos) s.dir) = _ at hq
      rw [h,hd,hp] at hq
      simp [turn,move,Direction.left] at hq
      omega
  have hd' : (step s).dir = .east := by simp [step,hc,hd,turn,Direction.right]
  have hc' : (step s).board (step s).pos = false := by
    cases h : (step s).board (step s).pos
    · rfl
    · apply False.elim
      apply he
      change move (step s).pos (turn ((step s).board (step s).pos) (step s).dir) = _
      rw [h,hd',hq]
      rfl
  have hs := particle_source s
  have ht := particle_target s
  rw [particle_head,hc,hd'] at hs
  rw [particle_head,hc',hd'] at ht
  unfold LeftSwap
  rw [← hp,← hq,hs,particle_head,particle_head,hc,hc']
  simp only [Direction.horizontal,ite_true,bit,Bool.false_eq_true,ite_false] at ht ⊢
  simp
  omega

private theorem west_pair {s : State} {x y : Int}
    (hp : s.pos = (x+1,y)) (hq : (step s).pos = (x,y)) (hd : s.dir = .north)
    (he : (step (step s)).pos ≠ (x,y+1)) : LeftSwap s x y := by
  have hc : s.board s.pos = true := by
    cases h : s.board s.pos
    · change move s.pos (turn (s.board s.pos) s.dir) = _ at hq
      rw [h,hd,hp] at hq
      simp [turn,move,Direction.right] at hq
      omega
    · rfl
  have hd' : (step s).dir = .west := by simp [step,hc,hd,turn,Direction.left]
  have hc' : (step s).board (step s).pos = true := by
    cases h : (step s).board (step s).pos
    · apply False.elim
      apply he
      change move (step s).pos (turn ((step s).board (step s).pos) (step s).dir) = _
      rw [h,hd',hq]
      rfl
    · rfl
  have hs := particle_source s
  have ht := particle_target s
  rw [particle_head,hc,hd'] at hs
  rw [particle_head,hc',hd'] at ht
  unfold LeftSwap
  rw [← hp,← hq,hs,particle_head,particle_head,hc,hc']
  simp only [Direction.horizontal,ite_true,bit] at ht ⊢
  simp
  omega

theorem Traverses.horizontal {s : State} {x y : Int} (h : Traverses s x y) :
    (step s).dir.horizontal = true := by
  have he : (step s).pos = move s.pos (step s).dir := rfl
  unfold Traverses at h
  rw [he] at h
  cases hx : (step s).dir <;> simp only [Direction.horizontal] <;>
    simp_all [move,Prod.ext_iff] <;> omega

theorem arrival_north {s : State} {x y : Int} (hp : (step s).pos = (x,y))
    (hh : (step s).dir.horizontal = false) (ha : s.pos ≠ (x,y+1)) :
    (step s).dir = .north := by
  change move s.pos (step s).dir = _ at hp
  cases hx : (step s).dir <;> simp only [hx,move,Direction.horizontal,Prod.ext_iff] at hp hh ⊢
  all_goals first | trivial | contradiction | exact (ha (by apply Prod.ext <;> simp only <;> omega)).elim

/-- If neither endpoint is approached from or exited to the north, the
horizontal update is exactly a leftward exclusion move. -/
theorem exposed_swap {s : State} {x y : Int} (h : Traverses (step s) x y)
    (ha : s.pos ≠ (x,y+1)) (hb : s.pos ≠ (x+1,y+1))
    (ha' : (step (step (step s))).pos ≠ (x,y+1))
    (hb' : (step (step (step s))).pos ≠ (x+1,y+1)) : LeftSwap (step s) x y := by
  have hh := h.horizontal
  rw [axis_turn,Bool.not_eq_true'] at hh
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact east_pair hp hq (arrival_north hp hh ha) hb'
  · exact west_pair hp hq (arrival_north hp hh hb) ha'

theorem Highest.exchange {s : State} {y : Int} (h : Highest s y) (x : Int) :
    ∃ T, ∀ t ≥ T, Traverses (run s t) x y → LeftSwap (run s t) x y := by
  have hq (w : Int) : Quiet s (w,y+1) := by
    intro hr
    have := h.2 _ hr
    simp only at this
    omega
  obtain ⟨T,hT⟩ := (hq x).eventual
  obtain ⟨U,hU⟩ := (hq (x+1)).eventual
  refine ⟨T+U+1,fun t ht hc => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
  exact exposed_swap (s := run s i) hc (hT i (by omega)) (hU i (by omega))
    (hT (i+3) (by omega)) (hU (i+3) (by omega))

theorem Highest.north_visits {s : State} {y : Int} (h : Highest s y) {x : Int}
    (ha : axisParity s = weight (x,y) % 2) (c : Bool) (T : Nat) :
    ∃ t ≥ T, (run s t).pos = (x,y) ∧ (run s t).dir = .north ∧ (run s t).board (x,y) = c := by
  have hq : Quiet s (x,y+1) := by
    intro hr
    have := h.2 _ hr
    simp only at this
    omega
  obtain ⟨U,hU⟩ := hq.eventual
  obtain ⟨t,ht,hp,hc⟩ := (h.pair x).1.either_color (T+U+1) c
  have hh : (run s t).dir.horizontal = false :=
    (axis_here _).mp (by rw [axisParity_run,hp,ha])
  obtain ⟨i,rfl⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
  exact ⟨i+1,by omega,hp,arrival_north (s := run s i) hp hh (hU i (by omega)),hc⟩

/-- Every horizontal edge of the highest recurrent row is crossed
arbitrarily late, not merely the row's individual sites. -/
theorem Highest.crosses {s : State} {y : Int} (h : Highest s y) (x : Int) (T : Nat) :
    ∃ t ≥ T, Traverses (run s t) x y := by
  by_cases ha : axisParity s = weight (x,y) % 2
  · obtain ⟨t,ht,hp,hd,hc⟩ := h.north_visits ha false T
    exact ⟨t,ht,Or.inl ⟨hp,by simp [step,hp,hd,hc,move,turn,Direction.right]⟩⟩
  · have hb : axisParity s = weight (x+1,y) % 2 := by
      unfold axisParity weight at *
      omega
    obtain ⟨t,ht,hp,hd,hc⟩ := h.north_visits hb true T
    exact ⟨t,ht,Or.inr ⟨hp,by simp [step,hp,hd,hc,move,turn,Direction.left]⟩⟩

end LangtonsAnt.Returns
