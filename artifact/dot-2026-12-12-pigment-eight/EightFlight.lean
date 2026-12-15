import SealRepeat

/-!
# A guarded 103-step lookahead on a partially shown board

Only cells strictly east of a vertical gate are trusted. Reaching
the live stencil safely in this region certifies the whole future
there. The elementary implementation simulates only displayed ink.
-/
namespace LangtonsAnt.Pigment.Eight
open Fourteen Seal
set_option maxHeartbeats 0
variable {s : State} {f : FiniteState} {R : Int} {n : Nat}

structure Front (R : Int) (s : State) (f : FiniteState) : Prop where
  pos : s.pos=f.pos
  dir : s.dir=f.dir
  agree : ∀ p : Point, R<p.1 → s.board p=f.toState.board p

def lock (f : FiniteState) : Bool :=
  decide (f.dir=.east) && paint f.pos.1 f.pos.2 f.black

def pursue (R : Int) (f : FiniteState) : Nat → Bool
  | 0 => decide (R<f.pos.1) && lock f
  | k+1 => decide (R<f.pos.1) && (lock f || pursue R f.step k)

def Arrives (R : Int) (s : State) (n : Nat) : Prop :=
  ∃ i≤n, Track (run s i) ∧ ∀ j≤i, R<(run s j).pos.1

theorem Front.advance (h : Front R s f) (v : R<f.pos.1) :
    Front R (step s) f.step := by
  have c := h.agree f.pos v
  have e : (step s).pos=(step f.toState).pos ∧ (step s).dir=(step f.toState).dir := by
    simp only [step,h.pos,h.dir,c]
    exact ⟨rfl,rfl⟩
  rw [←FiniteState.toState_step] at e
  refine ⟨e.1,e.2,?_⟩
  intro p r
  rw [FiniteState.toState_step]
  simp only [step,flip,h.pos,h.agree p r]
  rfl

theorem Front.locks (h : Front R s f) (v : R<f.pos.1) :
    lock f=true ↔ Track s := by
  have field : Field s.board f.pos.1 f.pos.2 f.black := by
    intro i j _ _
    rw [h.agree _ (by simp only [site,seedPoint];omega)]
    simp [FiniteState.toState]
  rw [lock,Bool.and_eq_true,decide_eq_true_eq,paint_iff field]
  constructor
  · rintro ⟨d,m⟩
    exact track_of_seed (h.dir.trans d) (by rw [h.pos];exact m)
  intro t
  have g := t.matches
  rw [h.pos] at g
  exact ⟨h.dir.symm.trans t.heading,g⟩

theorem next (s : State) (i : Nat) : run s (i+1)=run (step s) i := by
  rw [Nat.add_comm,run_add];rfl

theorem soon :
    Arrives R s (n+1) ↔ R<s.pos.1 ∧ (Track s ∨ Arrives R (step s) n) := by
  constructor
  · rintro ⟨i,j,t,l⟩
    refine ⟨l 0 (by omega),?_⟩
    cases i with
    | zero => exact Or.inl t
    | succ i =>
      rw [next] at t
      refine Or.inr ⟨i,by omega,t,?_⟩
      intro k hk
      rw [←next]
      exact l _ (by omega)
  rintro ⟨x,t|⟨i,j,t,l⟩⟩
  · exact ⟨0,by omega,t,fun k hk => by rw [show k=0 by omega];exact x⟩
  refine ⟨i+1,by omega,by rw [next];exact t,?_⟩
  intro k le
  cases k with
  | zero => exact x
  | succ k => rw [next];exact l _ (by omega)

theorem pursuit (h : Front R s f) (n : Nat) :
    pursue R f n=true ↔ Arrives R s n := by
  induction n generalizing s f with
  | zero =>
    simp only [pursue,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨0,by omega,(h.locks a).mp b,?_⟩
      intro k j
      rw [show k=0 by omega,run_zero,h.pos];exact a
    rintro ⟨i,j,t,l⟩
    have a : R<f.pos.1 := by rw [←h.pos];exact l 0 (by omega)
    rw [show i=0 by omega] at t
    exact ⟨a,(h.locks a).mpr t⟩
  | succ n ih =>
    rw [pursue,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,soon,h.pos]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,by rw [←h.locks a,←ih (h.advance a)];exact b⟩
    rintro ⟨a,b⟩
    exact ⟨a,by rw [h.locks a,ih (h.advance a)];exact b⟩

theorem Arrives.future (a : Arrives R s n) (j : Nat) : R<(run s j).pos.1 := by
  obtain ⟨i,_,t,g⟩ := a
  by_cases e : j≤i
  · exact g _ e
  have k := (seed_stays t.heading t.matches (j-i)).1
  rw [←run_add,show i+(j-i)=j by omega] at k
  exact Int.lt_of_lt_of_le (g i (Nat.le_refl _)) k

theorem Arrives.standard (a : Arrives R s n) : EventuallyStandard s := by
  obtain ⟨i,_,t,_⟩ := a
  exact EventuallyStandard.of_run (n:=i) (seed_standard t.heading t.matches)

#print axioms Front.advance
#print axioms Front.locks
#print axioms pursuit
#print axioms Arrives.future
#print axioms Arrives.standard
end LangtonsAnt.Pigment.Eight
