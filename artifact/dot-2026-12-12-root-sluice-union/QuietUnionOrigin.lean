import QuietUnionBook

/-!
# What information determines the profile?

It is enough to know the initial hue and initial heading axis,
the observation times, the head position at each of those times,
and the selected difference lists. No unobserved intermediate
boards or turn colors enter this dependence statement.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue hue same_hue)
open RankClip (phase)
noncomputable section

def vertical : Direction → Bool
  | .north | .south => true
  | .east | .west => false

def origin (s : State) := (hue s.pos,vertical s.dir)

def advance (o : Hue × Bool) :=
  if o.2 then ((!o.1.1,o.1.2),false) else ((o.1.1,!o.1.2),true)

variable {s t : State} {E : List View} {e : View}

theorem next (s : State) : origin (step s)=advance (origin s) := by
  unfold origin advance
  cases hd : s.dir <;> cases hb : s.board s.pos <;>
    simp [step,turn,hd,hb,Direction.left,Direction.right,move,vertical,hue] <;>
    rw [←decide_not,decide_eq_decide] <;> omega

theorem clock (h : origin s=origin t) (C : Hue) : phase s C=phase t C := by
  have hh : hue s.pos=hue t.pos := congrArg Prod.fst h
  have ho : origin (step s)=origin (step t) := by rw [next,next,h]
  have ht : origin (step (step s))=origin (step (step t)) := by rw [next (step s),next (step t),ho]
  have h₁ : hue (run s 1).pos=hue (run t 1).pos := congrArg Prod.fst ho
  have h₂ : hue (run s 2).pos=hue (run t 2).pos := congrArg Prod.fst ht
  unfold phase
  rw [hh,h₁,h₂]

theorem bit_data (h : origin s=origin t) (hp : (run s e.time).pos=(run t e.time).pos)
    (C : Hue) (j i : Nat) : bit s e C j i=bit t e C j i := by
  simp only [bit,clock h,RankArea.height,RankArea.peak,RankArea.request,RankArea.size,
    RankArea.cohort,RankArea.radius,HueArea.distance,hp]
  rfl

theorem mask_data (h : origin s=origin t)
    (hp : ∀ e∈E, (run s e.time).pos=(run t e.time).pos)
    (C : Hue) (j i : Nat) : mask s E C j i=mask t E C j i := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change max (bit s e C j i) (mask s E C j i)=max (bit t e C j i) (mask t E C j i)
    rw [bit_data h (hp e (List.mem_cons_self ..)),ih (fun _ he => hp _ (List.mem_cons_of_mem _ he))]

theorem determined (h : origin s=origin t)
    (hp : ∀ e∈E, (run s e.time).pos=(run t e.time).pos) :
    envelope s E=envelope t E := by
  funext i
  simp only [envelope,load,mask_data h hp]

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
