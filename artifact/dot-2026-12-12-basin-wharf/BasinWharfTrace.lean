import BasinWharfFrame

/-!
# Three consecutive entries at a single height

These explicit traces only apply when each new eastern launch
starts at the same height as the first one. No assumptions about
the western trajectory between launches enter the color ledger.
-/
namespace LangtonsAnt.Basin.Wharf
open Cape.Channel

def pair := flip (flip blank (0,0)) (0,-1)

def quad :=
  flip (flip (flip (flip (flip (flip pair (0,0)) (0,1)) (1,1)) (1,0)) (0,0)) (0,1)

variable {s : State} {N t : Nat} {X Y : Int} {p : Point}

theorem first (h : Frame s N X Y t (0,0) .east blank)
    (he : X+3≤(run s N).pos.1) : Frame s N X Y (t+2) (-1,-1) .west pair := by
  have h1 : Frame s N X Y (t+1) (0,-1) .south _ := h.go he false (.inl rfl) rfl
  exact h1.go he false (.inl rfl) rfl

theorem second (h : Frame s N X Y t (0,0) .east pair)
    (he : X+3≤(run s N).pos.1) : Frame s N X Y (t+6) (-1,1) .west quad := by
  have h1 : Frame s N X Y (t+1) (0,1) .north _ := h.go he true (.inl rfl) rfl
  have h2 : Frame s N X Y (t+2) (1,1) .east _ := h1.go he false (.inl rfl) rfl
  have h3 : Frame s N X Y (t+3) (1,0) .south _ := h2.go he false (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h4 : Frame s N X Y (t+4) (0,0) .west _ := h3.go he false (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h5 : Frame s N X Y (t+5) (0,1) .north _ := h4.go he false (.inl rfl) rfl
  exact h5.go he true (.inl rfl) rfl

theorem third (h : Frame s N X Y t (0,0) .east quad)
    (he : X+3≤(run s N).pos.1) :
    ∃ b, Frame s N X Y (t+18) (-1,3) .west b := by
  have h1 : Frame s N X Y (t+1) (0,1) .north _ := h.go he true (.inl rfl) rfl
  have h2 : Frame s N X Y (t+2) (1,1) .east _ := h1.go he false (.inl rfl) rfl
  have h3 : Frame s N X Y (t+3) (1,2) .north _ := h2.go he true (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h4 : Frame s N X Y (t+4) (2,2) .east _ := h3.go he false (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h5 : Frame s N X Y (t+5) (2,1) .south _ := h4.go he false (.inr (.inr ⟨rfl,by decide⟩)) rfl
  have h6 : Frame s N X Y (t+6) (1,1) .west _ := h5.go he false (.inr (.inr ⟨rfl,by decide⟩)) rfl
  have h7 : Frame s N X Y (t+7) (1,2) .north _ := h6.go he false (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h8 : Frame s N X Y (t+8) (0,2) .west _ := h7.go he true (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h9 : Frame s N X Y (t+9) (0,3) .north _ := h8.go he false (.inl rfl) rfl
  have h10 : Frame s N X Y (t+10) (1,3) .east _ := h9.go he false (.inl rfl) rfl
  have h11 : Frame s N X Y (t+11) (1,2) .south _ := h10.go he false (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h12 : Frame s N X Y (t+12) (0,2) .west _ := h11.go he false (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h13 : Frame s N X Y (t+13) (0,1) .south _ := h12.go he true (.inl rfl) rfl
  have h14 : Frame s N X Y (t+14) (1,1) .east _ := h13.go he true (.inl rfl) rfl
  have h15 : Frame s N X Y (t+15) (1,2) .north _ := h14.go he true (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h16 : Frame s N X Y (t+16) (0,2) .west _ := h15.go he true (.inr (.inl ⟨rfl,by decide⟩)) rfl
  have h17 : Frame s N X Y (t+17) (0,3) .north _ := h16.go he false (.inl rfl) rfl
  exact ⟨_,h17.go he true (.inl rfl) rfl⟩

end LangtonsAnt.Basin.Wharf
