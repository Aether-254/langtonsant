import BasinInletReport
import BasinChannelReport

/-!
# Width-ten records, separated by western contacts

The turn direction is never reflected. The reference ordinate
is retained from Channel: in the upper frame physical levels run
from −1 through 9, not from 0 through 10. This keeps the special
western point at the same relative level as in Channel.
-/
namespace LangtonsAnt.Basin.Strait
open Grid Cone Reed Gulf Inlet
open Cape (Bounce)
open Cape.Channel (PointAt Struck)

inductive Shape where
  | vacant
  | single
  | remote
  deriving DecidableEq

def Profile (s : State) (q : Bool) (X y : Int) : Shape → Prop
  | .vacant => ¬At s q (X-1) (y+3)
  | .single => At s q (X-1) (y+3)
  | .remote => ∃ x a, Sharp s 10 q x a X y ∧ Remote s 10 q x a X y

structure Frame (s : State) (q : Bool) (X y : Int) (m : Shape) : Prop where
  cap : Cap s 10
  trigger : Trigger s 10 q X y
  bounce : Bounce s q X y
  profile : Profile s q X y m

def firstLevel : Shape → Int
  | .vacant => 4
  | .single => 3
  | .remote => 5

variable {s : State} {q : Bool} {m : Shape} {X y z v : Int} {i j : Nat}

theorem Frame.interval (e : Frame s q X y m) (hp : At s q X z) : y≤z ∧ z≤y+10 := by
  have := e.trigger.edge.here _ hp
  cases q <;> simp [base,sign] at this <;> omega

theorem Frame.west (e : Frame s q X y m) (hp : At s q (X-1) z) : y+3≤z := by
  have := e.trigger.edge.west _ hp
  cases q <;> simp [base,sign,gate] at this <;> omega

theorem Frame.single (e : Frame s q X y m) (hp : At s q (X-1) (y+3)) : m=.single := by
  cases m
  · exact False.elim (e.profile hp)
  · rfl
  obtain ⟨_,_,_,r⟩ := e.profile
  have := r.west _ hp
  omega

theorem Frame.struck (e : Frame s q X y m) (hs : Struck s q X y i j) : m=.single := by
  obtain ⟨k,_,_,hp⟩ := hs
  exact e.single ⟨k,hp⟩

theorem Frame.gate (e : Frame s q X y m) (hp : Seen s (X-1) v) :
    firstLevel m≤sign q v-y := by
  have hz : At s q (X-1) (sign q v) := by rwa [At,sign_twice]
  have := e.west hz
  cases m
  · have hn : sign q v≠y+3 := by
      intro he
      rw [he] at hz
      cases e.single hz
    simp only [firstLevel];omega
  · simp only [firstLevel];omega
  obtain ⟨_,_,_,r⟩ := e.profile
  have := r.west _ hz
  simp only [firstLevel];omega

theorem Frame.lower (e : Frame s q X y m) :
    At s q X (y+1) ∧ At s q (X+1) (y+1) := by
  have hs := e.trigger.edge.side
  have h := Cape.rise hs e.trigger.low (fun h => by have := e.interval h;omega)
  exact ⟨h,Cape.flank hs h (fun hh => by have := e.west hh;omega)⟩

theorem Frame.corner (e : Frame s q X y m)
    (hi : (run s i).pos=(X,sign q y)) : readColor s i=false := by
  have hs := e.trigger.edge.side
  have hu : Cape.Once s q X y := by
    apply Cape.low_once
    · intro hh;rw [hh] at hs;dsimp only at hs;omega
    · intro h;have := e.interval h;omega
    intro h;have := e.west h;omega
  obtain ⟨k,_,hk,hc⟩ := Cone.first e.trigger.low hs e.trigger.edge.blank
  rw [hu i k hi hk]
  exact hc

end LangtonsAnt.Basin.Strait
