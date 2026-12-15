import CompassVision

/-!
# Exact position observation thresholds

A test may use the initial position plus every subsequent position
up to the specified move. A known heading recovers the color bound
for all radii. Without heading the threshold persists only through
radius three; beyond this even complete position streams can agree.
-/
namespace LangtonsAnt.Pigment.Compass
open Fuse Meter SpanRay
set_option maxHeartbeats 0
variable {R n : Nat} {P : State → Prop} {α : Type}

def Judge (P : State → Prop) (R n : Nat) {α : Type} (side : FiniteState → α) :=
  ∃ test : α → List Point → Bool, ∀ f : FiniteState, f.black.Nodup → Bounded f.toState R →
    (test (side f) (steps f.toState n)=true ↔ P f.toState)

def Known (P : State → Prop) (R n : Nat) := Judge P R n FiniteState.dir

def Blind (P : State → Prop) (R n : Nat) := Judge P R n (fun _ => ())

def Counted (P : State → Prop) (R n : Nat) := Judge P R n (fun f => f.black.length)

def Whole (P : State → Prop) (R : Nat) :=
  ∃ test : Nat → (Nat → Point) → Bool, ∀ f : FiniteState, f.black.Nodup → Bounded f.toState R →
    (test f.black.length (fun k => (run f.toState k).pos)=true ↔ P f.toState)

def Four : Prop := Last 68 ∧ Pocket.capacity 68≤4 ∧ price 68=17

theorem equal_paths (d : Four) (l : 4≤R) :
    ∃ f g, Doubles R 17 f g := by
  obtain ⟨a,b,c⟩ := d
  rw [←c]
  exact doubles a ((Pocket.fits_iff Pocket.capacities).mpr (by omega)) (by omega)

theorem needed (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState)
    (side : FiniteState → α)
    (agrees : ∀ f g, f.black.length=g.black.length → f.pos=g.pos → f.dir=g.dir → side f=side g)
    (j : Judge P R n side) : Pocket.budget R≤n := by
  obtain ⟨test,ok⟩ := j
  by_cases e : Pocket.budget R≤n
  · exact e
  have l : 3≤R := by
    by_cases u : R≤2
    · rw [Pocket.tiny u] at e;omega
    omega
  obtain ⟨_,f,g,_,_,h,a,b⟩ := Pocket.hard Pocket.capacities Pocket.targets l
  have path : steps f.toState n=steps g.toState n := by
    simp only [steps,List.map_inj_left,List.mem_range]
    exact fun k t => (h.motion k (by omega)).1
  have x := (ok f h.left a).mpr ((eq f).mpr h.good)
  rw [agrees f g (h.sizeL.trans h.sizeR.symm) h.pos h.dir,path] at x
  exact (h.bad ((eq g).mp ((ok g h.right b).mp x))).elim

theorem whole_small (d : Four) (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState)
    (j : Whole P R) : R≤3 := by
  obtain ⟨test,ok⟩ := j
  by_cases e : R≤3
  · exact e
  obtain ⟨f,g,h⟩ := equal_paths d (by omega : 4≤R)
  have p : (fun k => (run f.toState k).pos)=(fun k => (run g.toState k).pos) := funext h.trace
  have x := (ok f h.left h.boxL).mpr ((eq f).mpr h.good)
  rw [h.lenL,←h.lenR,p] at x
  exact (h.bad ((eq g).mp ((ok g h.right h.boxR).mp x))).elim

theorem extend (h : Counted P R n) : Whole P R := by
  obtain ⟨test,ok⟩ := h
  exact ⟨fun c x => test c ((List.range (n+1)).map x),ok⟩

theorem known_exact (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState) :
    Known P R n ↔ Pocket.budget R≤n := by
  constructor
  · exact needed eq _ (fun _ _ _ _ e => e)
  exact fun l => ⟨oriented R n,fun f _ b => (oriented_iff l b).trans (eq f).symm⟩

theorem bound (d : Four) (a : ReturnPlan)
    (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState) :
    (Blind P R n ↔ R≤3 ∧ Pocket.budget R≤n) ∧
    (Counted P R n ↔ R≤3 ∧ Pocket.budget R≤n) := by
  have left : R≤3 ∧ Pocket.budget R≤n → Blind P R n :=
    fun h => ⟨fun _ => blind R n,fun f _ b => (blind_small a h.1 h.2 b).trans (eq f).symm⟩
  have extra : Blind P R n → Counted P R n := by
    rintro ⟨t,ok⟩
    exact ⟨fun _ => t (),ok⟩
  have right : Counted P R n → R≤3 ∧ Pocket.budget R≤n :=
    fun h => ⟨whole_small d eq (extend h),needed eq _ (fun _ _ e _ _ => e) h⟩
  exact ⟨⟨fun h => right (extra h),left⟩,⟨right,fun h => extra (left h)⟩⟩

theorem whole (d : Four) (a : ReturnPlan)
    (eq : ∀ f : FiniteState, P f.toState ↔ Immediate f.toState) :
    Whole P R ↔ R≤3 :=
  ⟨whole_small d eq,fun h => extend ((bound d a eq).2.mpr ⟨h,Nat.le_refl _⟩)⟩

#print axioms equal_paths
#print axioms needed
#print axioms whole_small
#print axioms known_exact
#print axioms bound
#print axioms whole
end LangtonsAnt.Pigment.Compass
