import KeelLift

/-!
# A one-mark launch template

Only the origin is black in the fresh closed half-plane.
Nineteen specified rear bits suffice; the rest of the rear is free.
The finite table checks a contact at each of those sites and bounds
the rear footprint until the standard latch.
-/
namespace LangtonsAnt.Pigment.Lumen
open Fourteen
set_option maxHeartbeats 800000
variable {s : State} {f : FiniteState} {p : Point} {i n : Nat}

def black : List Point := [(-5,0),(-5,1),(-4,-1),(-3,-1),(-3,0),(-2,-1),(-2,0),(-1,0)]
def white : List Point :=
  [(-4,0),(-4,1),(-4,2),(-4,3),(-3,1),(-3,2),(-2,-2),(-2,1),(-1,-2),(-1,-1),(0,-1)]
def rear := black++white
def starter : FiniteState := ⟨(0,0)::black,(0,0),.east⟩

def marks : List (Point × Nat) :=
  [((-5,0),43),((-5,1),42),((-4,-1),45),((-3,-1),46),((-3,0),31),
   ((-2,-1),49),((-2,0),32),((-1,0),11),((-4,0),44),((-4,1),41),
   ((-4,2),36),((-4,3),37),((-3,1),22),((-3,2),23),((-2,-2),52),
   ((-2,1),21),((-1,-2),51),((-1,-1),50)]

def before : Nat → Bool
  | 0 => true
  | k+1 => before k && decide (0≤weight (starter.run k).pos ∨ (starter.run k).pos∈rear)

def reads (u : Point × Nat) :=
  decide (u.2<53 ∧ (starter.run u.2).pos=u.1)

def Probe :=
  before 247=true ∧ Keel.latch (starter.run 247)=true ∧
  (starter.run 247).pos=(5,2) ∧ (starter.run 247).dir=.north ∧
  marks.all reads=true ∧ (starter.run 57).pos=(0,-1)
instance : Decidable Probe := by unfold Probe;infer_instance

theorem placed (a : (f.run i).pos=p) :
    (run f.toState i).pos=p := by rw [←FiniteState.toState_run];exact a

theorem finite (a : before n=true) :
    ∀ j<n, 0≤weight (run starter.toState j).pos ∨ (run starter.toState j).pos∈rear := by
  induction n with
  | zero => intro j b;omega
  | succ n ih =>
    rw [before,Bool.and_eq_true,decide_eq_true_eq] at a
    intro j h
    by_cases e : j=n
    · rw [e,←FiniteState.toState_run]
      exact a.2
    exact ih a.1 _ (by omega)

theorem protected_tail (q : s.pos=(5,2)) (h : Seal.Track (rotateState .east s)) (k : Nat) :
    4≤weight (run s k).pos := by
  have u := seed_stays h.heading h.matches k
  rw [rotate_run] at u
  have l := u.1
  have c := Keel.ceiling (X:=s.pos.2) (Y:= -s.pos.1) u
  change s.pos.2≤(run s k).pos.2 at l
  change -(run s k).pos.1≤ -s.pos.1+3 at c
  rw [q] at l c
  unfold weight;omega

theorem Probe.safe (a : Probe) (k : Nat) :
    0≤weight (run starter.toState k).pos ∨ (run starter.toState k).pos∈rear := by
  by_cases l : k<247
  · exact finite a.1 _ l
  obtain ⟨j,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt l)
  have h := (Keel.entered a.2.1).1
  rw [FiniteState.toState_run] at h
  have b := protected_tail (placed a.2.2.1) h j
  rw [run_add]
  exact .inl (by omega)

theorem Probe.contacts (a : Probe) (h : p∈rear) :
    (∃ k<53, (run starter.toState k).pos=p) ∨
      (p=(0,-1) ∧ (run starter.toState 57).pos=p) := by
  have e : rear=marks.map Prod.fst++[(0,-1)] := by rfl
  rw [e,List.mem_append] at h
  rcases h with m|m
  · obtain ⟨⟨q,k⟩,v,rfl⟩ := List.mem_map.mp m
    have l := List.all_eq_true.mp a.2.2.2.2.1 _ v
    rw [reads,decide_eq_true_eq] at l
    exact .inl ⟨k,l.1,placed l.2⟩
  obtain rfl := List.mem_singleton.mp m
  exact .inr ⟨rfl,placed a.2.2.2.2.2⟩

#print axioms finite
#print axioms protected_tail
#print axioms Probe.safe
#print axioms Probe.contacts
end LangtonsAnt.Pigment.Lumen
