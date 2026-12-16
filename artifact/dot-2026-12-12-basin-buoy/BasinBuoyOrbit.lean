import BasinJettyReport

/-!
# A fresh square cannot launch before the first exit

Three consecutive white turns complete a four-edge square.
If its third turn is the very first visit to that square of
the lattice, the initial turn must have been black. Hence a
fresh initial board provides an additional earlier white visit.
-/
namespace LangtonsAnt.Basin.Buoy
open Grid Gulf Pier Cone Cape

variable {s : State} {q : Bool} {x y : Int} {k : Nat}

theorem white (w : readColor s k=false) :
    (run s (k+1)).dir=(run s k).dir.right := by
  change turn (readColor s k) _=_
  rw [w];rfl

theorem orbit (a : readColor s (k+1)=false) (b : readColor s (k+2)=false)
    (c : readColor s (k+3)=false) : (run s (k+4)).pos=(run s k).pos := by
  have step (i : Nat) : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
  rw [step (k+3),step (k+2),step (k+1),step k,white c,white b,white a]
  cases (run s (k+1)).dir <;> simp [move,Direction.right] <;> omega

theorem prior (hk : 0<k) (a : readColor s (k+1)=false) (b : readColor s (k+2)=false)
    (first : ∀ j, (run s j).pos=(run s (k+3)).pos → k+3≤j) : readColor s k=true := by
  cases hw : readColor s k
  · obtain ⟨i,e⟩ : ∃ i,k=i+1 := ⟨k-1,by omega⟩
    subst k
    have := first i (orbit hw a b).symm
    omega
  rfl

theorem thrice (hs : s.pos.1<x) (hc : Clear s x) (e : Touch s q x y k)
    (a : readColor s (k+1)=false) (b : readColor s (k+2)=false)
    (c : readColor s (k+3)=false)
    (first : ∀ j, (run s j).pos=(run s (k+3)).pos → k+3≤j) :
    Thrice s q x y := by
  have he := prior (e.pos hs) a b first
  have p : Pier.Hit s q x (y-1) k true := ⟨by rw [show y-1+1=y by omega];exact e,he⟩
  obtain ⟨i,hi,hp⟩ := p.fresh hc
  have := hp.diff p
  have hu := hp.here
  rw [show y-1+1=y by omega] at hu
  exact ⟨i,k,k+4,by omega,by omega,by omega,hu,e,(orbit a b c).trans e⟩

end LangtonsAnt.Basin.Buoy
