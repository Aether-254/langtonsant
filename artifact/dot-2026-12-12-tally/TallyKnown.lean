import TallyPairs

/-!
# Optimal observation lengths with incoming information

For a known heading, a motion record and a read record have the
same worst-case cost. Even adding the exact initial black count
and pose to the read observer does not reduce that cost.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Meter Fuse SpanRay Compass
set_option maxHeartbeats 0
variable {R C n : Nat} {P : State → Prop} {f : FiniteState}

structure Evidence : Prop where
  chart : Chart
  dots : DotOK
  bases : BaseOK
  small : TightOK

theorem pair (d : Evidence) (l : 0<toll R C) :
    Pair R C (toll R C-1) := by
  have r : 3≤R := by
    by_cases e : R≤2
    · rw [tiny (Or.inl e)] at l;omega
    omega
  have c : 11≤C := by
    by_cases e : C≤10
    · rw [tiny (Or.inr e)] at l;omega
    omega
  by_cases b : 12≤C
  · exact spare_pair d.chart d.bases r b
  have u : C=11 := by omega
  subst C
  obtain ⟨a,x,y,m,q⟩ := d.small
  rw [eleven r]
  split
  · exact short_pair 12 (Or.inl rfl) ((Pocket.fits_iff Pocket.capacities).mpr (by omega))
      (by rw [x];unfold Near Meter.spare;simp only;omega) (by decide) (by decide) a
  exact short_pair 83 (Or.inr rfl) ((Pocket.fits_iff Pocket.capacities).mpr (by omega))
    (by rw [y];unfold Near Meter.spare;simp only;omega) (by decide) (by decide) known_fees.2.2.1

theorem decisive (d : Evidence) (l : 0<toll R C) :
    ∃ c f g, c≤C ∧ Twins (toll R C-1) c f g ∧ Bounded f.toState R ∧ Bounded g.toState R ∧
      readColor f.toState (toll R C-1)≠readColor g.toState (toll R C-1) := by
  obtain ⟨c,f,g,u,t,b,x⟩ := pair d l
  refine ⟨c,f,g,u,t,b,x,?_⟩
  intro e
  have a : sample f.toState (toll R C)=sample g.toState (toll R C) := by
    simp only [sample,List.map_inj_left,List.mem_range]
    intro k w
    by_cases y : k=toll R C-1
    · rw [y];exact e
    exact t.same k (by omega)
  have y := (recognizes d.chart d.dots b (t.sizeL ▸ u) (Nat.le_refl _)).mpr t.good
  rw [a] at y
  exact t.bad ((recognizes d.chart d.dots x (t.sizeR ▸ u) (Nat.le_refl _)).mp y)

def Judge (P : State → Prop) (R C : Nat) {α : Type} (view : FiniteState → α) :=
  ∃ classify : α → Bool, ∀ f : FiniteState, f.black.Nodup → f.black.length≤C → Bounded f.toState R →
    (classify (view f)=true ↔ P f.toState)

def ReadsOnly (P : State → Prop) (R C n : Nat) :=
  Judge P R C (fun f => sample f.toState n)

def Rich (P : State → Prop) (R C n : Nat) :=
  Judge P R C (fun f => (f.black.length,f.pos,f.dir,sample f.toState n,steps f.toState n))

def Oriented (P : State → Prop) (R C n : Nat) :=
  Judge P R C (fun f => (f.dir,steps f.toState n))

def motion (R C n : Nat) (d : Direction) (xs : List Point) :=
  screen R C (decode xs n (color d (bearing (visit xs 0) (visit xs 1))))

theorem motion_test (d : Evidence) (l : toll R C≤n) (b : Bounded f.toState R)
    (u : f.black.length≤C) :
    motion R C n f.dir (steps f.toState n)=true ↔ Immediate f.toState := by
  unfold motion
  have a : decode (steps f.toState n) n (color f.dir
      (bearing (visit (steps f.toState n) 0) (visit (steps f.toState n) 1)))=sample f.toState n := by
    by_cases k : n=0
    · subst n;simp [sample,decode]
    rw [clue f.dir rfl (by omega),complete]
  rw [a]
  exact recognizes d.chart d.dots b u l

#print axioms pair
#print axioms decisive
#print axioms motion_test
end LangtonsAnt.Pigment.Tally
