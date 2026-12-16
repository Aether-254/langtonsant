import TurnPair

/-!
# A local chart for a partial function: distance and endpoint
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

/-- A sink or selected cycle break has distance zero and points to itself.
    Every other edge spends one unit of distance, with the endpoint unchanged.
    A break's outgoing edge must target a path ending at that same break. -/
def Local (f : Nat → Option Nat) (r b : Nat → Nat) (z : Nat) : Prop :=
  match f z with
  | none => r z=0 ∧ b z=z
  | some y => if r z=0 then b z=z ∧ b y=z else r z=r y+1 ∧ b z=b y

def Guide (f : Nat → Option Nat) (r b : Nat → Nat) := ∀ z, Local f r b z

/-- Only breaks with an outgoing edge make a positive return claim. -/
def Claim (f : Nat → Option Nat) (r : Nat → Nat) (z k : Nat) :=
  r z=0 ∧ ∃ y, f z=some y ∧ k=r y+1

variable {f : Nat → Option Nat} {r b : Nat → Nat} {z y i k : Nat}

theorem halt (h : Guide f r b) (hr : r z=0) : b z=z := by
  have hx := h z
  unfold Local at hx
  cases he : f z <;> simp [he,hr] at hx
  · exact hx
  exact hx.1

theorem down (h : Guide f r b) (hr : 0<r z) :
    ∃ y, f z=some y ∧ r z=r y+1 ∧ b z=b y := by
  have hx := h z
  unfold Local at hx
  cases he : f z with
  | none => simp [he,Nat.ne_of_gt hr] at hx
  | some y =>
    simp [he,Nat.ne_of_gt hr] at hx
    exact ⟨y,rfl,hx⟩

theorem descend (h : Guide f r b) (hi : i≤r z) (hw : walk f z i=some y) :
    r z=r y+i ∧ b z=b y := by
  induction i generalizing z with
  | zero =>
    obtain rfl := Option.some.inj hw
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨w,he,hr,hb⟩ := down h (by omega : 0<r z)
    rw [walk_next,he,Option.bind_some] at hw
    obtain ⟨hr',hb'⟩ := ih (by omega) hw
    exact ⟨by omega,hb.trans hb'⟩

theorem endpoint (h : Guide f r b) (z : Nat) :
    walk f z (r z)=some (b z) ∧ r (b z)=0 := by
  suffices hh : ∀ n y, r y=n → walk f y n=some (b y) ∧ r (b y)=0 from hh _ z rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [halt h hy]
    exact ⟨rfl,hy⟩
  | succ n ih =>
    intro y hy
    obtain ⟨w,he,hr,hb⟩ := down h (by omega : 0<r y)
    rw [walk_next,he,Option.bind_some,hb]
    exact ih w (by omega)

theorem circuit (h : Guide f r b) (hc : Claim f r z k) : Circuit f z k := by
  obtain ⟨hr,y,he,rfl⟩ := hc
  have hx := h z
  simp [Local,he,hr] at hx
  refine ⟨by omega,by rw [walk_next,he,Option.bind_some,(endpoint h y).1,hx.2],?_⟩
  rintro (_|j) hj hh
  · omega
  rw [walk_next,he,Option.bind_some] at hh
  by_cases hi : j≤r y
  · have := (descend h hi hh).1
    omega
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.halt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.down
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.descend
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.endpoint
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.circuit
