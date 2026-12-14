import FourteenSurface

/-!
# Soundness of one observer's exterior closure

The segment length, not a termination assumption on the finite-state
table, is the decreasing induction measure.
-/
namespace LangtonsAnt.Fourteen.Corner
set_option maxHeartbeats 0
variable {X B : Int} {s : State} {high : Bool} {m n : Nat} {Q : Exterior} {F : Frontier}

def Belief (high : Bool) (Q : Exterior) (F : Frontier) (X B : Int) (s : State) (m : Nat) : Prop :=
  Holds high Q F m (xx X s.pos) (yy X B s.pos) s.dir

theorem inside_step (H : Hidden high X B s.board m) (R : Belief high Q F X B s m)
    (hi : Inside high (xx X s.pos) (yy X B s.pos)) :
    ∃ m', Hidden high X B (step s).board m' ∧
        Ready high Q F m' (xx X (step s).pos) (yy X B (step s).pos) (step s).dir := by
  have hg := H.flip_at hi
  rw [coords] at hg
  refine ⟨_,hg,?_⟩
  have hu := H _ _ hi
  rw [coords] at hu
  have hd : (step s).dir =
      turn (m.testBit (index high (xx X s.pos) (yy X B s.pos))) s.dir := by
    rw [←hu];rfl
  have hm := after_step s X B
  have hx := congrArg Prod.fst hm
  have hy := congrArg Prod.snd hm
  change xx X (step s).pos = _ at hx
  change yy X B (step s).pos = _ at hy
  rw [hx,hy,hd]
  exact R.1.next hi

theorem descend (C : Closed high Q F) (S : Segment X B s (n+1)) (hn : 0<n)
    (H : Hidden high X B s.board m) (R : Belief high Q F X B s m) :
    ∃ m', Hidden high X B (step s).board m' ∧ Belief high Q F X B (step s) m' := by
  have hb := no_bounce S
  by_cases hi : Inside high (xx X s.pos) (yy X B s.pos)
  · obtain ⟨m',H',R'⟩ := inside_step H R hi
    exact ⟨m',H',R',fun _ h d => False.elim (hb h d)⟩
  · have hw := western S (by omega)
    have hq := R.1.exterior hw hi (band S)
    have hm := H.flip_outside hi
    rw [coords] at hm
    refine ⟨m,hm,?_,fun _ h d => False.elim (hb h d)⟩
    by_cases he : Inside high (xx X (step s).pos) (yy X B (step s).pos)
    · obtain ⟨i,hi',hp,hd⟩ := crossing hw (band S) hi (after_step s X B) he (aligned (tail S))
      have hx : xx X (step s).pos=(surface high i).1 := congrArg Prod.fst hp
      have hy : yy X B (step s).pos=(surface high i).2 := congrArg Prod.snd hp
      rw [hx,hy,hd]
      exact C.entry m hq i hi'
    · exact Ready.of_exterior hq (western (tail S) hn) he

theorem exposed_colour (S : Segment X B s 1) :
    (step s).board (move (step s).pos .west) = decide (s.dir=.north) := by
  obtain ⟨hd,_,_,_,hm⟩ := final_step S
  rw [hm]
  change flip s.board s.pos s.pos = _
  change turn (s.board s.pos) s.dir = .east at hd
  cases h : s.board s.pos <;> cases k : s.dir <;>
    simp [flip,h,k,turn,Direction.left,Direction.right] at hd ⊢

theorem terminal (C : Closed high Q F) (S : Segment X B s 1)
    (H : Hidden high X B s.board m) (R : Belief high Q F X B s m) :
    ∃ m', Hidden high X B (step s).board m' ∧ F (shot B (step s)) m' := by
  obtain ⟨_,he,hx,hy,hm⟩ := final_step S
  have hb := band (tail (n:=0) S)
  have h0 := band S
  by_cases hi : Inside high (xx X s.pos) (yy X B s.pos)
  · obtain ⟨m',H',R'⟩ := inside_step H R hi
    refine ⟨m',H',?_⟩
    have hl := R'.launch he hb
    have hc := H' _ _ hi
    rw [coords] at hc
    have hh : xx X (step s).pos-1=xx X s.pos := by omega
    rw [hh,hy,←hc] at hl
    unfold shot
    rw [hm,←xy_weight X,hy]
    exact hl
  · have hq := R.1.exterior (western S (by omega)) hi h0
    have hh := H.flip_outside hi
    rw [coords] at hh
    refine ⟨m,hh,?_⟩
    unfold shot
    rw [exposed_colour S,← xy_weight X]
    by_cases hd : s.dir=.north
    · have hf := R.2 hi (by omega) hd
      have hv : (xx X (step s).pos+yy X B (step s).pos).toNat-1 =
          (xx X s.pos+yy X B s.pos).toNat := by omega
      simpa only [hd,decide_true,↓reduceIte,hv] using hf
    · let j := (xx X (step s).pos).toNat
      have hj : (j:Int) = xx X (step s).pos := by unfold j;omega
      have hv : (xx X (step s).pos+yy X B (step s).pos).toNat=2*j := by omega
      have h1 : (j:Int)-1=xx X s.pos := by omega
      have h2 : (j:Int)=yy X B s.pos := by omega
      have hn : ¬Inside high ((j:Int)-1) j := by rw [h1,h2];exact hi
      simp [hd,hv]
      exact C.omitted _ hq j (by omega) (by omega) hn

theorem observer (C : Closed high Q F) (S : Segment X B s n) (hn : 0<n)
    (H : Hidden high X B s.board m) (R : Belief high Q F X B s m) :
    ∃ m', Hidden high X B (run s n).board m' ∧ F (shot B (run s n)) m' := by
  induction n generalizing m s with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact terminal C S H R
    | succ n =>
      obtain ⟨m',H',R'⟩ := descend C S (by omega) H R
      rw [←step_add]
      exact ih (tail S) (by omega) H' R'

end LangtonsAnt.Fourteen.Corner
