import FourteenSilent

namespace LangtonsAnt.Fourteen.Corner
set_option maxHeartbeats 0

variable {X B x y : Int} {s : State} {high : Bool} {d : Direction} {n : Nat} {p : Point}

theorem step_add (s : State) (n : Nat) : run (step s) n = run s (n+1) := by
  rw [Nat.add_comm,run_add]
  rfl

theorem tail (S : Segment X B s (n+1)) : Segment X B (step s) n := by
  constructor
  · intro i hi;rw [step_add];exact S.band (i+1) (by omega)
  · intro i hi;rw [step_add];exact S.west (i+1) (by omega)
  · rw [step_add];exact S.arrive
  · rw [step_add];exact S.east

theorem band (S : Segment X B s n) :
    0≤xx X s.pos + yy X B s.pos ∧ xx X s.pos + yy X B s.pos≤14 := by
  rw [xy_weight]
  have h := S.band 0 (by omega)
  rw [run_zero] at h
  omega

theorem western (S : Segment X B s n) (hn : 0<n) : xx X s.pos < yy X B s.pos := by
  have h := S.west 0 hn
  rw [run_zero] at h
  unfold lambda at h
  unfold xx yy
  omega

theorem aligned (S : Segment X B s n) :
    (xx X s.pos + yy X B s.pos + (if s.dir.horizontal then 1 else 0)) % 2 = 1 := by
  rw [xy_weight]
  have he := axisParity_run s n
  have hp := S.arrive
  unfold lambda at hp
  simp only [axisParity,S.east,Direction.horizontal,↓reduceIte,weight] at he
  change ((s.pos.1+s.pos.2)-B+(if s.dir.horizontal then 1 else 0))%2=1
  cases hd : s.dir <;> simp only [hd,Direction.horizontal,Bool.false_eq_true,↓reduceIte] at he ⊢ <;> omega

theorem crossing (h : x<y) (hb : 0≤x+y ∧ x+y≤14) (ho : ¬ Inside high x y)
    (hm : p=move (x,y) d)
    (hi : Inside high p.1 p.2)
    (ha : (p.1+p.2+(if d.horizontal then 1 else 0))%2=1) :
    ∃ i : Nat, i<3 ∧ p=surface high i ∧ d=inward high := by
  subst p
  cases high
  · cases d <;>
      simp only [move,Direction.horizontal,Bool.false_eq_true,↓reduceIte,Inside] at ho hi ha <;>
      try omega
    refine ⟨(x+2).toNat/2,by omega,?_,rfl⟩
    apply Prod.ext <;> simp only [move,surface,Bool.false_eq_true,↓reduceIte] <;> omega
  · cases d <;>
      simp only [move,Direction.horizontal,Bool.false_eq_true,↓reduceIte,Inside] at ho hi ha <;>
      try omega
    refine ⟨(y-6).toNat/2,by omega,?_,rfl⟩
    apply Prod.ext <;> simp only [move,surface,↓reduceIte] <;> omega

theorem after_step (s : State) (X B : Int) :
    (xx X (step s).pos,yy X B (step s).pos) =
      move (xx X s.pos,yy X B s.pos) (step s).dir :=
  xy_move X B s.pos (step s).dir

theorem no_bounce (S : Segment X B s (n+1)) :
    xx X (step s).pos+1=yy X B (step s).pos → (step s).dir=.north → False := by
  intro h hd
  have hw := western S (by omega)
  have eq := after_step s X B
  rw [hd] at eq
  simp only [move,Prod.mk.injEq] at eq
  omega

theorem final_step (S : Segment X B s 1) :
    (step s).dir=.east ∧ xx X (step s).pos=yy X B (step s).pos ∧
    xx X (step s).pos=xx X s.pos+1 ∧ yy X B (step s).pos=yy X B s.pos ∧
    move (step s).pos .west=s.pos := by
  have hd : (step s).dir=.east := S.east
  have hp : lambda (step s).pos=2*X-B := S.arrive
  have mv : (step s).pos=move s.pos .east :=
    (congrArg (move s.pos) hd)
  exact ⟨hd,by unfold xx yy;unfold lambda at hp;omega,
    by rw [mv];simp only [move,xx];omega,
    by rw [mv];rfl,by rw [mv];simp [move]⟩

end LangtonsAnt.Fourteen.Corner
