import FourteenWindowTrace

/-!
# Observers with excursions outside the guarded levels

Outside a triangular observer the underlying mask still belongs to its
exterior set, even if the trajectory moves outside the band. Carry this
membership explicitly: a vacuous wall result of the local walk would
not by itself suffice to reconstruct it.
-/
namespace LangtonsAnt.Fourteen.Window
open Corner
set_option maxHeartbeats 0

variable {s : State} {X B : Int} {n m t h b d : Nat} {high : Bool}
  {Q : Exterior} {F : Frontier}

theorem near {p : Point} (hi : Inside high (xx X p) (yy X B p)) :
    2*X-B-6 ≤ lambda p := by
  unfold lambda
  cases high <;> simp only [Inside,xx,yy,Bool.false_eq_true,↓reduceIte] at hi <;> omega

theorem Reach.bound (S : Reach X B s n) (hc : 2*X-B-7 ≤ lambda s.pos) :
    0≤xx X s.pos + yy X B s.pos ∧ xx X s.pos + yy X B s.pos≤14 := by
  have hb : B≤weight s.pos ∧ weight s.pos≤B+14 := S.guard 0 (by omega) hc
  rw [xy_weight]
  omega

theorem Reach.western (S : Reach X B s n) (hn : 0<n) : xx X s.pos < yy X B s.pos := by
  have h := S.west 0 hn
  rw [run_zero] at h
  unfold lambda at h
  unfold xx yy
  omega

theorem Reach.aligned (S : Reach X B s n) :
    (xx X s.pos + yy X B s.pos + (if s.dir.horizontal then 1 else 0)) % 2 = 1 := by
  rw [xy_weight]
  have he := axisParity_run s n
  have hp := S.arrive
  unfold lambda at hp
  simp only [axisParity,S.east,Direction.horizontal,↓reduceIte,weight] at he
  change ((s.pos.1+s.pos.2)-B+(if s.dir.horizontal then 1 else 0))%2=1
  cases hd : s.dir <;> simp only [hd,Direction.horizontal,Bool.false_eq_true,↓reduceIte] at he ⊢ <;> omega

theorem Reach.visible (S : Reach X B s n) (hv : Visible X B s.board b) :
    Visible X B (run s n).board b := by
  induction n generalizing s with
  | zero => exact hv
  | succ n ih =>
    rw [←step_add]
    exact ih S.tail (vis_flip hv (S.western (by omega)))

theorem Reach.no_bounce (S : Reach X B s (n+1)) :
    xx X (step s).pos+1=yy X B (step s).pos → (step s).dir=.north → False := by
  intro h hd
  have hw := S.western (by omega)
  have eq := after_step s X B
  rw [hd] at eq
  simp only [move,Prod.mk.injEq] at eq
  omega

def Watch (high : Bool) (Q : Exterior) (F : Frontier) (X B : Int) (s : State)
    (m : Nat) : Prop :=
  Belief high Q F X B s m ∧ (¬Inside high (xx X s.pos) (yy X B s.pos) → Q m)

theorem Watch.descend (C : Closed high Q F) (S : Reach X B s (n+1)) (hn : 0<n)
    (H : Hidden high X B s.board m) (W : Watch high Q F X B s m) :
    ∃ m', Hidden high X B (step s).board m' ∧ Watch high Q F X B (step s) m' := by
  have hb := S.no_bounce
  have hw := S.western (by omega)
  have hw' := S.tail.western hn
  have hm := step_bounds s
  by_cases hi : Inside high (xx X s.pos) (yy X B s.pos)
  · obtain ⟨m',H',R'⟩ := inside_step H W.1 hi
    refine ⟨m',H',⟨R',fun _ h d => False.elim (hb h d)⟩,?_⟩
    have hc := near hi
    exact fun ho => R'.exterior hw' ho (S.tail.bound (by omega))
  have hq := W.2 hi
  have hg := H.flip_outside hi
  rw [coords] at hg
  refine ⟨m,hg,⟨?_,fun _ h d => False.elim (hb h d)⟩,fun _ => hq⟩
  by_cases he : Inside high (xx X (step s).pos) (yy X B (step s).pos)
  · have hc := near he
    obtain ⟨i,hi',hp,hd⟩ := crossing hw (S.bound (by omega)) hi (after_step s X B)
      he S.tail.aligned
    have hx : xx X (step s).pos=(surface high i).1 := congrArg Prod.fst hp
    have hy : yy X B (step s).pos=(surface high i).2 := congrArg Prod.snd hp
    rw [hx,hy,hd]
    exact C.entry m hq i hi'
  · exact Ready.of_exterior hq hw' he

theorem Watch.follow (C : Closed high Q F) (S : Reach X B s n) (hn : 0<n)
    (H : Hidden high X B s.board m) (W : Watch high Q F X B s m) :
    ∃ m', Hidden high X B (run s n).board m' ∧ F (shot B (run s n)) m' := by
  induction n generalizing m s with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact terminal C (S.short (by omega)) H W.1
    | succ n =>
      obtain ⟨m',H',W'⟩ := W.descend C S (by omega) H
      rw [←step_add]
      exact ih S.tail (by omega) H' W'

theorem Reach.start (S : Reach X B s n) (hn : 0<n) (hs : Starts high F)
    (hw : lambda s.pos<2*X-B-6) (hz : Hidden high X B s.board 0) :
    ∃ z, Hidden high X B (run s n).board z ∧ F (shot B (run s n)) z := by
  obtain ⟨Q,C,hq⟩ := hs
  have ho : ¬Inside high (xx X s.pos) (yy X B s.pos) :=
    fun h => Int.not_le_of_gt hw (near h)
  refine Watch.follow C S hn hz
    ⟨⟨Ready.of_exterior hq (S.western hn) ho,?_⟩,fun _ => hq⟩
  intro _ hp
  unfold xx yy at hp
  unfold lambda at hw
  omega

theorem Reach.transfer (S : Reach (X+d) B (run s t) n) (hn : 0<n)
    (ht : Transfer high m b h d F) (hw : WestAt X B s t b h)
    (hm : Hidden high X B s.board m) :
    ∃ z, Hidden high (X+d) B (run (run s t) n).board z ∧ F (shot B (run (run s t) n)) z := by
  obtain ⟨Q,C,hh⟩ := ht
  refine Watch.follow C S hn ((hm.west hw).projected hw.2.2.2.2.1 d) ?_
  have hx : xx (X+d) (run s t).pos = ((h/2:Nat):Int)-d := by
    rw [hw.2.2.1];simp only [westPoint,xx];omega
  have hy : yy (X+d) B (run s t).pos = ((h/2:Nat):Int)+1+d := by
    rw [hw.2.2.1];simp only [westPoint,yy];omega
  unfold Watch Belief
  rw [hx,hy,hw.2.2.2.1]
  have hl := hw.1
  exact ⟨hh,fun h' => hh.1.exterior (by omega) h' (by omega)⟩

end LangtonsAnt.Fourteen.Window
