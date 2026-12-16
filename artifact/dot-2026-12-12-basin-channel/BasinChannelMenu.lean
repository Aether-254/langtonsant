import BasinChannelCut

/-!
# The ordinary entry menu and the unique possible exception

All heights here are physical ordinates relative to the bottom of
the ten-site window. Before any return, there are three allowed entry
heights for each sign. For the upper sign only, height six could
pass the parity test, but a paired bounce cannot be the first entry.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid Cone Spray

def initial (q : Bool) : List Int := if q then [0,2,4] else [4,6,8]

def exits (q : Bool) : List Int := if q then [1,3,5] else [3,5,7,9]

variable {s : State} {q : Bool} {X Y y : Int} {t j : Nat}

theorem Enter.menu (e : Enter s X j) (g : Edge s 9 q X Y) :
    level s Y j ∈ initial q ∨ (q=true ∧ level s Y j=6) := by
  have hh := g.here (run s j).pos.2 ⟨j,Prod.ext e.here rfl⟩
  have hp := (Oct.parity Y e.here e.dir).trans g.form
  have hg := g.allowed e.here e.dir
  cases q <;> simp [level,initial,gate,tag] at hg hp ⊢ <;> omega

theorem Exit.menu (e : Exit s X t) (g : Edge s 9 q X Y) :
    level s Y t ∈ exits q := by
  have hh := g.here _ ⟨t-1,e.came⟩
  have hg := g.west (run s t).pos.2 ⟨t,Prod.ext e.here rfl⟩
  have hp := axisParity_run s t
  rw [axisParity,weight,e.here,e.dir,Direction.horizontal] at hp
  have ha := g.form
  cases q <;> simp [level,exits,gate,tag] at hg hp ha ⊢ <;> omega

theorem Enter.previous (e : Enter s X j) (b : Bounce s true X y)
    (h : level s (base 9 true y) j=6) :
    ∃ k, j=k+3 ∧ (run s k).pos=(X,sign true (y+4)) ∧
      (run s (k+1)).pos=(X-1,sign true (y+4)) ∧
      (run s (k+2)).pos=(X-1,sign true (y+3)) := by
  have hp := e.came
  have := e.pos
  have he : (run s (j-1)).pos=(X-1,sign true (y+3)) := by
    rw [hp]
    simp [level,base,sign] at h ⊢
    omega
  obtain ⟨k,hk,h₀,h₁,h₂,_⟩ := b _ he
  exact ⟨k,by simp at hk;omega,h₀,h₁,h₂⟩

theorem first_menu (e : Single s q X y) (b : Bounce s q X y) (h : First s X j) :
    level s (base 9 q y) j ∈ initial q := by
  have he := first_entry e.edge.side h
  rcases he.menu e.edge with h₀|⟨rfl,h₀⟩
  · exact h₀
  obtain ⟨k,hk,hp,_⟩ := he.previous b h₀
  have := h.2 k (by omega)
  rw [hp] at this
  exact False.elim (Int.lt_irrefl _ this)

end LangtonsAnt.Basin.Cape.Channel
