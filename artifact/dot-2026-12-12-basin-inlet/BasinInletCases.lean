import BasinInletPorts

/-!
# A complete list of contacts on the west's lowest possible row

These descriptions refer to actual queried points, not a local
launch menu. No other western columns at signed height y+3 are
allowed, and all lower signed heights are forbidden. In the deep
branch the two-contact case is absent.
-/
namespace LangtonsAnt.Basin.Inlet
open Reed Gulf Grid Cone

def Contact (s : State) (q : Bool) (X y : Int) (cols : List Int) :=
  ∀ t, t<X → (At s q t (y+3) ↔ t ∈ cols)

def Near (s : State) (q : Bool) (x X y : Int) :=
  Contact s q X y [] ∨
    (Contact s q X y [X-1] ∧ x<X-1 ∧ Cape.Once s q (X-1) (y+3) ∧ Cape.Bounce s q X y)

structure Remote (s : State) (w : Nat) (q : Bool) (x a X y : Int) : Prop where
  hits : Contact s q X y [X-3,X-2]
  adjacent : x=X-1
  exact_height : a=y+15
  west : ∀ z, At s q (X-1) z → y+15≤z+w
  left : Cape.Once s q (X-3) (y+3)
  right : Cape.Once s q (X-2) (y+3)
  turn : Turn s q X y

variable {s : State} {w n : Nat} {q : Bool} {x a X y : Int}

theorem near_of (h : Cap s w) (hw : w≤11) (b : Sharp s w q x a X y)
    (one : ∀ t, t<X → At s q t (y+3) → t=X-1) : Near s q x X y := by
  by_cases hp : At s q (X-1) (y+3)
  · right
    refine ⟨?_,b.first.advance (h.relax hw) hp,b.edge.single,b.bounce⟩
    intro t ht
    rw [List.mem_singleton]
    exact ⟨one t ht,fun he => by rw [he];exact hp⟩
  left
  intro t ht
  exact ⟨fun hu => False.elim (hp (by rwa [one _ ht hu] at hu)),
    fun hm => False.elim (List.not_mem_nil hm)⟩

theorem Wall.near (u : Wall s q X y) (h : Cap s w) (hw : w≤11)
    (b : Sharp s w q x a X y) : Near s q x X y :=
  near_of h hw b (fun _ ht hp => by have := u ht hp;omega)

theorem remote (h : Cap s w) (hw : w≤11) (b : Sharp s w q x a X y)
    (u : Skirt s q X y) (hs : s.pos.1<X-3) (hc : Clear s (X-3))
    (p : At s q (X-2) (y+3)) : Remote s w q x a X y := by
  have hl := (edge_pair h hw b u hs).mp p
  obtain ⟨hx,ha,hz⟩ := edge_high h hw b p
  have he : ¬At s q (X-1) (y+3) := fun hv => by have := hz _ hv;omega
  have hr : Cape.Once s q (X-2) (y+3) := by
    apply east_once (by omega)
    · intro ht;have := u.shelf (by omega) ht;omega
    rwa [show X-2+1=X-1 by omega]
  refine ⟨?_,hx,ha,hz,?_,hr,turn_of_pair hs hc u hl hr⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro hv
      have := u.close ht hv
      have hn : t≠X-1 := fun hh => he (by rwa [←hh])
      omega
    rintro (rfl|rfl)
    · exact hl
    exact p
  apply Cape.low_once
  · intro hh;rw [hh] at hs;dsimp only at hs;omega
  · intro ht;have := u.shelf (by omega) ht;omega
  intro ht;have := u.close (by omega) ht;omega

theorem layout (h : Cap s w) (hw : w≤11) (e : Sample s w q n)
    (hn : 3≤n) (u : Skirt s q e.X e.y) :
    Near s q e.x e.X e.y ∨ Remote s w q e.x e.a e.X e.y := by
  obtain ⟨hs,hc,_⟩ := e.endpoint 0 (Nat.zero_le _)
  rw [run_zero] at hs hc
  have he : s.pos.1<e.X-3 := by omega
  by_cases hp : At s q (e.X-2) (e.y+3)
  · exact .inr (remote h hw e.record u he (fun p hh => hc _ (by omega)) hp)
  apply Or.inl
  apply near_of h hw e.record
  intro t ht hu
  have := u.close ht hu
  have h₂ : t≠e.X-2 := fun hh => hp (by rwa [←hh])
  have h₃ : t≠e.X-3 :=
    fun hh => hp ((edge_pair h hw e.record u he).mpr (by rwa [←hh]))
  omega

end LangtonsAnt.Basin.Inlet
