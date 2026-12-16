import BasinWharfTrace

/-!
# Genuine horizontal edges, tagged with orientation

A crossing is witnessed by consecutive poses at times i and i+1,
both strictly before N. Merely visiting both endpoints at some
unrelated times is not sufficient.
-/
namespace LangtonsAnt.Basin.Wharf
open Cape.Channel

def Cross (s : State) (N : Nat) (X Y : Int) (east : Bool) : Prop :=
  ∃ i, i+1<N ∧ (run s i).pos=((if east then X-1 else X),Y) ∧
    (run s (i+1)).pos=((if east then X else X-1),Y)

def Edge (s : State) (N : Nat) (X Y : Int) := ∃ d, Cross s N X Y d

def Split (Y z : Int) := z≤Y-2 ∨ Y+2≤z

def Form (s : State) (N : Nat) (X Y : Int) :=
  Cross s N X Y true ∧ Cross s N X (Y-1) false ∧
  ((∃ z, Split Y z ∧ Cross s N X z true ∧ Cross s N X (z-1) false) ∨
    (Cross s N X (Y+1) false ∧ ((∃ z, Split Y z ∧ Cross s N X z true) ∨
      Cross s N X (Y+3) false)))

variable {s : State} {N t j : Nat} {X Y a : Int} {b : Board} {d : Bool}

theorem east (he : X+3≤(run s N).pos.1) (ht : t≤N) (h : Enter s X t) :
    Cross s N X (run s t).pos.2 true := by
  have h₀ := h.pos
  have h₁ := h.here
  have hn : t≠N := by intro hn;rw [hn] at h₁;omega
  exact ⟨t-1,by omega,h.came,by rw [show t-1+1=t by omega];exact Prod.ext h₁ rfl⟩

theorem west (he : X+3≤(run s N).pos.1) (ht : 0<t)
    (h : Frame s N X Y t (-1,a) .west b) : Cross s N X (Y+a) false := by
  have h₀ : Exit s X t := ⟨ht,by rw [h.here];rfl,h.face⟩
  have hn := h.before he (by change (-1:Int)<3;decide)
  have hp := h₀.came
  rw [h.here] at hp
  exact ⟨t-1,by omega,hp,by rw [show t-1+1=t by omega];exact h.here⟩

theorem Cross.occupied (h : Cross s N X Y d) : Hit s N (X-1) Y ∧ Hit s N X Y := by
  obtain ⟨i,hi,h₁,h₂⟩ := h
  cases d
  · exact ⟨⟨i+1,hi,h₂⟩,⟨i,by omega,h₁⟩⟩
  exact ⟨⟨i,by omega,h₁⟩,⟨i+1,hi,h₂⟩⟩

theorem separate (ht : Enter s X t) (hj : Enter s X j)
    (h : (run s j).pos.2≠(run s t).pos.2) :
    Split (run s t).pos.2 (run s j).pos.2 := by
  have h₁ := east_parity ht.here ht.dir
  have h₂ := east_parity hj.here hj.dir
  unfold Split
  omega

theorem other (he : X+3≤(run s N).pos.1) (h : Frame s N X Y j (0,a) .east pair)
    (ha : a≤ -2 ∨ 2≤a) : Cross s N X (Y+a-1) false := by
  have h₀ : pair (0,a)=false := by
    simp [pair,flip,blank,show a≠-1 by omega,show a≠0 by omega]
  have h₁ : pair (0,a-1)=false := by
    simp [pair,flip,blank,show a-1≠-1 by omega,show a-1≠0 by omega]
  have f₁ : Frame s N X Y (j+1) (0,a-1) .south _ := h.go he false (.inl rfl) h₀
  have f₂ : Frame s N X Y (j+2) (-1,a-1) .west _ :=
    f₁.go he false (.inl rfl) (by simp [flip,h₁];omega)
  rw [show Y+a-1=Y+(a-1) by omega]
  exact west he (by omega) f₂

end LangtonsAnt.Basin.Wharf
