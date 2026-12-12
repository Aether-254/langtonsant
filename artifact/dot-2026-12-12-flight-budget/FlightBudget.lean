import PeriodicTerminal

namespace LangtonsAnt.FreshPieces
open EastExcursionReplay

def axisTick (s : State) : Int := if s.dir.horizontal then 1 else 0

theorem x_one_step (s : State) :
    2*((step s).pos.1-s.pos.1)+axisTick s ≤ 1+axisTick (step s) ∧
    2*(s.pos.1-(step s).pos.1)+axisTick s ≤ 1+axisTick (step s) := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [step,axisTick,hd,hc,turn,Direction.left,Direction.right,Direction.horizontal,move] <;> omega

theorem x_move_budget (s : State) (n : Nat) :
    2*((run s n).pos.1-s.pos.1)+axisTick s ≤ (n:Int)+axisTick (run s n) ∧
    2*(s.pos.1-(run s n).pos.1)+axisTick s ≤ (n:Int)+axisTick (run s n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := x_one_step (run s n)
    change (2*((run s (n+1)).pos.1-(run s n).pos.1)+axisTick (run s n) ≤ 1+axisTick (run s (n+1))) ∧
      (2*((run s n).pos.1-(run s (n+1)).pos.1)+axisTick (run s n) ≤ 1+axisTick (run s (n+1))) at h
    omega

/-- Every excursion pays both for reaching a high column and for
the displacement back to its endpoint. The two axis charges at
the intermediate pose cancel. -/
theorem x_peak_budget (s : State) {i n : Nat} (hi : i≤n) :
    2*(2*(run s i).pos.1-s.pos.1-(run s n).pos.1)+axisTick s ≤
      (n:Int)+axisTick (run s n) := by
  have h₁ := (x_move_budget s i).1
  have h₂ := (x_move_budget (run s i) (n-i)).2
  rw [←run_add,show i+(n-i)=n by omega] at h₂
  omega

private theorem exit_pose {s : State} {X : Int}
    (hx : X≤s.pos.1) (hnext : (step s).pos.1<X) :
    (step s).pos.1=X-1 ∧ (step s).dir=.west := by
  have hr : (step s).pos.1=(move s.pos (step s).dir).1 := rfl
  cases hd : (step s).dir <;> simp [hd,move] at hr ⊢ <;> omega

/-- Every earlier returning launch stays within a period-sized
horizontal search box, regardless of the transverse coordinate. -/
theorem earlier_excursion_peak {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hm : 0<v.1) (hp : 0<P) {X : Int} {a e : Nat}
    (ha : T≤a+1) (he : a<e) (hc : Crossing X s a) (hl : LastEastCrossing s X e) :
    ∃ r, a+1<r ∧ r≤e ∧ ¬East X (run s r) ∧
      ∀ j, a+1≤j → j<r → X≤(run s j).pos.1 ∧ 4*((run s j).pos.1-X)+2 < P := by
  obtain ⟨r,hr,hr',hrt,hw,hg⟩ := earlier_crossing_returns_before_period h hm hp ha he hl
  have hentry := (crossing_pose hc).1
  have hdir := (crossing_pose hc).2
  have hX : (run s (a+1)).pos.1=X := congrArg Prod.fst hentry
  have hstrict : a+1<r := by
    by_cases hh : a+1=r
    · exact (hw (hh ▸ hc.2)).elim
    · omega
  have lastEast := hg (r-1) (by omega) (by omega)
  have lastWest : (step (run s (r-1))).pos.1<X := by
    change (run s (r-1+1)).pos.1<X
    rw [show r-1+1=r by omega]
    exact Int.lt_of_not_ge hw
  obtain ⟨hY,hdir'⟩ := exit_pose lastEast lastWest
  change (run s (r-1+1)).pos.1=X-1 at hY
  change (run s (r-1+1)).dir=.west at hdir'
  rw [show r-1+1=r by omega] at hY hdir'
  refine ⟨r,hstrict,hr',hw,fun j hj hj' => ⟨hg j hj hj',?_⟩⟩
  have hz := x_peak_budget (run s (a+1)) (show j-(a+1)≤r-(a+1) by omega)
  rw [←run_add,←run_add,show a+1+(j-(a+1))=j by omega,show a+1+(r-(a+1))=r by omega,
    hX,hY] at hz
  simp only [axisTick,hdir,hdir',Direction.horizontal,ite_true] at hz
  omega

/-- During the terminal launch's first whole period, the maximum east
overshoot is bounded by the period and the given displacement. -/
theorem terminal_period_peak {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) {X : Int} {e : Nat}
    (ht : T≤e+1) (hl : LastEastCrossing s X e) {i : Nat} (hi : i≤P) :
    4*((run s (e+1+i)).pos.1-X) ≤ (P:Int)+2*v.1 := by
  have hX : (run s (e+1)).pos.1=X := congrArg Prod.fst (crossing_pose hl.1).1
  have hpos := congrArg Prod.fst (h (e+1) ht).1
  have hdir := (h (e+1) ht).2
  change (run s (e+1+P)).pos.1=(run s (e+1)).pos.1+v.1 at hpos
  have hc := x_peak_budget (run s (e+1)) hi
  rw [←run_add,←run_add,hpos,hX] at hc
  simp only [axisTick,hdir] at hc
  omega

#print axioms x_peak_budget
#print axioms earlier_excursion_peak
#print axioms terminal_period_peak

/-- Four quarter-turns of this inequality give a finite search box
for every period segment. Its centre is the midpoint of the endpoints. -/
theorem period_segment_projection {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (r : Direction) {t i : Nat}
    (ht : T≤t) (hi : i≤P) :
    4*((rotatePoint r (run s (t+i)).pos).1-(rotatePoint r (run s t).pos).1) ≤
      (P:Int)+2*(rotatePoint r v).1 := by
  let u := rotateState r s
  have hr : HighwayFrom u T P (rotatePoint r v) := h.rotate r
  have hp := congrArg Prod.fst (hr t ht).1
  change (run u (t+P)).pos.1=(run u t).pos.1+(rotatePoint r v).1 at hp
  have hh := (hr t ht).2
  have hB := x_peak_budget (run u t) hi
  rw [←run_add,←run_add,hp] at hB
  simp only [axisTick,hh] at hB
  have ha : (run u (t+i)).pos.1=(rotatePoint r (run s (t+i)).pos).1 := by
    unfold u
    rw [rotate_run]
    rfl
  have hb : (run u t).pos.1=(rotatePoint r (run s t).pos).1 := by
    unfold u
    rw [rotate_run]
    rfl
  rw [ha,hb] at hB
  omega

theorem terminal_peak_134 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hP : P≤134) (hv : v.1=3)
    {X : Int} {e : Nat} (ht : T≤e+1) (hl : LastEastCrossing s X e) {i : Nat} (hi : i≤P) :
    (run s (e+1+i)).pos.1≤X+35 := by
  have hb := terminal_period_peak h ht hl hi
  omega

#print axioms period_segment_projection
#print axioms terminal_peak_134

end LangtonsAnt.FreshPieces
