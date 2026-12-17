import BasinDockPath

/-!
# The two four-step loops and the shared transfer

The entry and exit lows occur at offsets 2 and 8. The ten-step
distance from the first peak query to the last has eleven queried
colors: black, four whites, black, four whites, black.
-/
namespace LangtonsAnt.Basin.Dock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

structure Pass (s : State) (q : Bool) (x y z w : Int) (n : Nat) : Prop where
  early : Turn s q x y (n+2)
  free : EndFree s q x y
  late : Turn s q z w (n+8)
  gate : readColor s (n+5)=true
  release : readColor s (n+6)=false

def Pattern (s : State) (n : Nat) :=
  readColor s n=true ∧
  readColor s (n+1)=false ∧ readColor s (n+2)=false ∧
  readColor s (n+3)=false ∧ readColor s (n+4)=false ∧
  readColor s (n+5)=true ∧
  readColor s (n+6)=false ∧ readColor s (n+7)=false ∧
  readColor s (n+8)=false ∧ readColor s (n+9)=false ∧
  readColor s (n+10)=true

variable {s : State} {q : Bool} {x y r : Int} {i j n t : Nat}

variable {z w : Int}

theorem flip (v : Turn s q x y (i+2)) (p : readColor s i=true) :
    readColor s (i+4)=false := by
  cases c : readColor s (i+4)
  · rfl
  obtain ⟨l,u,_⟩ := Weir.return_loop v
  rw [Nat.add_sub_cancel] at l
  have a : Pier.Hit s q (x+1) y i true := ⟨l,p⟩
  have b : Pier.Hit s q (x+1) y (i+4) true := ⟨u,c⟩
  obtain ⟨k,hk,tk,m⟩ := a.between b (by omega)
  rcases show k=i+1 ∨ k=i+2 ∨ k=i+3 by omega with e|e|e
  · subst k
    have up := v.up.here
    have east := v.east.here
    have g := m.here
    cases q
    · change Touch s false (x+1) (y-1+1) (i+1) at east
      have := congrArg Prod.snd (east.symm.trans g)
      simp [sign] at this;omega
    change Touch s true x (y+1) (i+1) at up
    have := congrArg Prod.fst (up.symm.trans g)
    simp at this;omega
  · subst k
    have := congrArg Prod.fst (v.low.symm.trans m.here)
    simp at this;omega
  subst k
  have up := v.up.here
  have east := v.east.here
  have g := m.here
  cases q
  · change Touch s false x (y+1) (i+3) at up
    have := congrArg Prod.fst (up.symm.trans g)
    simp at this;omega
  change Touch s true (x+1) (y-1+1) (i+3) at east
  have := congrArg Prod.snd (east.symm.trans g)
  simp [sign] at this;omega

theorem Pass.pattern (u : Pass s q x y z w n) (e : Tip s q x y) : Pattern s n := by
  obtain ⟨a,b⟩ := sides u.early
  obtain ⟨c,d⟩ := sides u.late
  obtain ⟨l,_,_⟩ := Weir.return_loop u.early
  rw [Nat.add_sub_cancel] at l
  have first := Buoy.prior (l.pos e.limits.2.side) a u.early.mid (u.early.first e u.free)
  have last : readColor s (n+10)=true := by
    cases he : readColor s (n+10)
    · have t := (Weir.return_loop u.late).2.2
      rw [show n+8-2=n+6 by omega] at t
      exact False.elim (t ⟨u.release,he⟩)
    rfl
  exact ⟨first,a,u.early.mid,b,flip u.early first,u.gate,u.release,c,u.late.mid,d,last⟩

end LangtonsAnt.Basin.Dock
