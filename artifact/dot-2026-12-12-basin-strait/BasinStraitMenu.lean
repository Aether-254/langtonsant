import BasinStraitFrame

/-!
# Ordinary entries, allowed exits, and the unique pulse

All lists here give physical levels relative to base 9 q y.
The initial upper list [0,2,4] has signed offsets [9,7,5].
The upper exceptional entry 6 has signed offset 3 and cannot
be the initial entry. The corresponding lower exit is at 3.
-/
namespace LangtonsAnt.Basin.Strait
open Grid Cone Spray
open Cape.Channel (level Enter Exit first_entry)

def initial (q : Bool) (m : Shape) : List Int :=
  if q then [0,2,4] else if m=.remote then [6,8,10] else [4,6,8,10]

def exits (q : Bool) (m : Shape) : List Int :=
  if q then (if m=.remote then [-1,1,3] else [-1,1,3,5])
  else if m=.single then [3,5,7,9] else [5,7,9]

variable {s : State} {q : Bool} {m : Shape} {X y : Int} {t j : Nat}

theorem Frame.entry (e : Frame s q X y m) (a : Enter s X j) :
    level s (base 9 q y) j ∈ initial q m ∨
      (q=true ∧ m=.single ∧ level s (base 9 q y) j=6) := by
  have g := e.trigger.edge
  have hh := g.here (run s j).pos.2 ⟨j,Prod.ext a.here rfl⟩
  have hp := (Oct.parity (base 10 q y) a.here a.dir).trans g.form
  have hg := e.gate ⟨j-1,a.came⟩
  cases q <;> cases m <;>
    simp [initial,level,base,sign,tag,firstLevel] at hh hg hp ⊢ <;> omega

theorem Frame.exit (e : Frame s q X y m) (a : Exit s X t) :
    level s (base 9 q y) t ∈ exits q m := by
  have g := e.trigger.edge
  have hh := g.here _ ⟨t-1,a.came⟩
  have hg := e.gate (v:=(run s t).pos.2) ⟨t,Prod.ext a.here rfl⟩
  have hp := axisParity_run s t
  rw [axisParity,weight,a.here,a.dir,Direction.horizontal] at hp
  have ha := g.form
  cases q <;> cases m <;>
    simp [exits,level,base,sign,tag,firstLevel] at hh hg hp ha ⊢ <;> omega

theorem first_menu (e : Frame s q X y m) (h : First s X j) :
    level s (base 9 q y) j ∈ initial q m := by
  have he := first_entry e.trigger.edge.side h
  rcases e.entry he with h₀|⟨rfl,_,h₀⟩
  · exact h₀
  obtain ⟨k,hk,hp,_⟩ := he.previous e.bounce h₀
  have := h.2 k (by omega)
  rw [hp] at this
  exact False.elim (Int.lt_irrefl _ this)

end LangtonsAnt.Basin.Strait
