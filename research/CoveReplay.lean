import CoveCheck
import ArcReplay
import SillFrame

/-! At q=2 the cut column itself need not have a roof. The incoming
west step is still bounded by the column on its right. Both edges
stay fixed when the cut is advanced to q=1. -/
namespace LangtonsAnt.Twelve.Energy.Cove
open Sill

structure Zone (s : State) (X B : Int) (q : Nat) : Prop where
  pos : 0 < q
  cap : q ≤ 2
  low : ∀ i, X-5 ≤ (run s i).pos.1 → (run s i).pos.1 < X+q →
    Brink.Clean s B i → B ≤ weight (run s i).pos
  high : ∀ i, X+q-1 ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+12

variable {s : State} {X D B : Int} {q r a b t k : Nat}

theorem Zone.later (g : Zone s X B q) (hx : X ≤ D) (hr : 0 < r) (he : D+r = X+q) :
    Zone s D B r :=
  ⟨hr,by have := g.cap; omega,
    fun i h h' => g.low i (by omega) (by omega),fun i h => g.high i (by omega)⟩

theorem Zone.step_to (g : Zone s X B q) (f : Frame s X B t)
    (hx : (run s (t+1)).pos.1 ≤ X) : Frame s X B (t+1) := by
  refine ⟨f.west,f.fresh,f.axis,?_⟩
  intro j hj hw
  by_cases he : j=t+1
  · subst j
    have past : Brink.Clean s B (t+1) := fun i hi hp => (f.guard i (by omega) (by omega)).1
    exact ⟨g.low _ hw (by have := g.pos; omega) past, fun _ => by omega⟩
  exact f.guard j (by omega) hw

theorem Zone.return_bound (g : Zone s X B q) (h0 : s.pos.1 < X-4)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir=.west) :
    weight (run s t).pos ≤ B+11 := by
  cases t with
  | zero => rw [run_zero] at hx; omega
  | succ t =>
    have hm : (run s (t+1)).pos = move (run s t).pos .west := by rw [←hd];rfl
    rw [hm] at hx ⊢
    have := g.cap
    simp only [move,weight] at hx ⊢
    have hh := g.high t (by omega)
    unfold weight at hh
    omega

theorem Zone.excludes (g : Zone s X B q) (h0 : s.pos.1 < X-4) :
    Brink.ExcludesAt false s X B q := by
  intro t x h hx hy hd past hs
  have hu : weight (run s t).pos ≤ B+12 := by
    by_cases hx0 : x=0
    · have := g.return_bound h0 (t:=t) (by omega) (hd hx0)
      omega
    exact g.high t (by have := g.cap; omega)
  simp only [inBand,Bool.and_eq_true,decide_eq_true_eq]
  by_cases he : x < q
  · have := g.low t (by omega) (by omega) past
    omega
  simp only [Brink.stop,he,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at hs
  split at hs <;> first | contradiction | omega

theorem Zone.launch (g : Zone s X B q) (f : Frame s X B t)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (ha : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board b) (k : Nat) :
    Brink.TraceAt (X-5) (X+9) s X B a t
      (Brink.launch false q k b (weight (run s t).pos-B)) := by
  have hp := (f.guard t (by omega) (by omega)).1
  unfold Brink.launch
  apply Brink.roll_sound_at (by omega) (g.excludes f.west) (fun i hi => f.guard i (by omega))
  exact ⟨ha,hz,by omega,by omega,hd,by decide⟩

theorem Zone.no_retry {r : Item} (g : Zone s X B r.q) (f : Frame s X B t)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (hz : Tape (X+1) B (run s t).board r.z) :
    Arc.retry false r (weight (run s t).pos-B) ≠ true := by
  have hg : Arc.Safe false s X B r.q := by
    intro j
    simp only [Arc.blocked,Bool.false_eq_true,ite_false]
    rintro ⟨h,h'⟩
    have := g.cap
    have := g.high j (by omega)
    omega
  have past : Brink.Past X s (X+1) B t := by
    intro j hj h
    exact ⟨(f.guard j (by omega) (by omega)).1,
      fun _ => g.high j (by have := g.cap; omega)⟩
  exact Arc.no_retry hg (fun p hp => f.fresh p (by omega)) past hx hd hz

#print axioms Zone.launch
#print axioms Zone.no_retry
end LangtonsAnt.Twelve.Energy.Cove
