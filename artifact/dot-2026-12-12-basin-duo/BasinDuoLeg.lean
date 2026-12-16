import BasinFloodReport

/-!
# First turns at both ends of a nine-gap

For a column c and a lower height y, checkerboard parity selects a
unique side. The lower first turn and the first turn nine sites
higher must each have the selected horizontal neighbor. An outgoing
move from the last query may land at time N; both times are retained
until the separate cutoff argument.
-/
namespace LangtonsAnt.Basin.Duo
open Grid

def mate (s : State) (c y : Int) : Int :=
  if axisParity s=(c+y+1)%2 then c+1 else c-1

def Ends (s : State) (N : Nat) (c y : Int) :=
  Hit s N c y ∧ Hit s N c (y+9)

variable {s : State} {N : Nat} {c y z : Int}

theorem mate_side (s : State) (c y : Int) :
    mate s c y=c+1 ∨ mate s c y=c-1 := by
  unfold mate
  split <;> simp

theorem involution (s : State) (c y : Int) : mate s (mate s c y) y=c := by
  have hp : axisParity s=0 ∨ axisParity s=1 := by unfold axisParity;omega
  unfold mate
  split <;> split <;> omega

theorem Ends.unique (h : Ends s N c y) (h' : Ends s N c z)
    (hw : Wharf.Slim s N c 9) : y=z := by
  have := hw h.1 h'.2
  have := hw h'.1 h.2
  omega

theorem Ends.partner_unique (h : Ends s N c y) (h' : Ends s N c z)
    (hw : Wharf.Slim s N c 9) : mate s c y=mate s c z := by
  rw [h.unique h' hw]

theorem low (hs : s.pos.1<c) (hc : Clear s c)
    (hy : Hit s N c y) (hn : ¬Hit s (N+1) c (y-1)) :
    Hit s (N+1) (mate s c y) y := by
  obtain ⟨t,ht,ht',hp,hw⟩ := Cone.Shelf.first (q:=false) (y:=y) hy hs hc
  change (run s t).pos=(c,y) at hp
  have hin := Gap.came s ht
  rw [hp] at hin
  have hout : (run s (t+1)).pos=move (c,y) (run s t).dir.right := by
    change move (run s t).pos (turn ((run s t).board (run s t).pos) (run s t).dir)=_
    rw [hw,hp];rfl
  have hq := axisParity_run s t
  rw [axisParity,hp] at hq
  have h₁ : (run s (t-1)).pos≠(c,y-1) := fun h => hn ⟨_,by omega,h⟩
  have h₂ : (run s (t+1)).pos≠(c,y-1) := fun h => hn ⟨_,by omega,h⟩
  rw [hout] at h₂
  cases hd : (run s t).dir
  · simp [hd,move,Prod.ext_iff] at hin h₁;omega
  · simp [hd,Direction.right,move] at h₂
  · refine ⟨t+1,by omega,?_⟩
    rw [hout,hd]
    simp [Direction.right,move,mate]
    simp [hd,Direction.horizontal,weight] at hq
    intro;omega
  · refine ⟨t-1,by omega,?_⟩
    simp [hd,move,Prod.ext_iff] at hin
    simp [hd,Direction.horizontal,weight] at hq
    apply Prod.ext <;> dsimp [mate] <;> first | omega | split <;> omega

theorem high (hs : s.pos.1<c) (hc : Clear s c)
    (hy : Hit s N c (y+9)) (hn : ¬Hit s (N+1) c (y+9+1)) :
    Hit s (N+1) (mate s c y) (y+9) := by
  obtain ⟨t,ht,ht',hp,hw⟩ := Cone.Shelf.first (q:=false) (y:=y+9) hy hs hc
  change (run s t).pos=(c,y+9) at hp
  have hin := Gap.came s ht
  rw [hp] at hin
  have hout : (run s (t+1)).pos=move (c,y+9) (run s t).dir.right := by
    change move (run s t).pos (turn ((run s t).board (run s t).pos) (run s t).dir)=_
    rw [hw,hp];rfl
  have hq := axisParity_run s t
  rw [axisParity,hp] at hq
  have h₁ : (run s (t-1)).pos≠(c,y+9+1) := fun h => hn ⟨_,by omega,h⟩
  have h₂ : (run s (t+1)).pos≠(c,y+9+1) := fun h => hn ⟨_,by omega,h⟩
  rw [hout] at h₂
  cases hd : (run s t).dir
  · refine ⟨t+1,by omega,?_⟩
    rw [hout,hd]
    simp [Direction.right,move,mate]
    simp [hd,Direction.horizontal,weight] at hq
    intro;omega
  · refine ⟨t-1,by omega,?_⟩
    simp [hd,move,Prod.ext_iff] at hin
    simp [hd,Direction.horizontal,weight] at hq
    apply Prod.ext <;> dsimp [mate] <;> first | omega | split <;> omega
  · simp [hd,move,Prod.ext_iff] at hin h₁;omega
  · simp [hd,Direction.right,move] at h₂

end LangtonsAnt.Basin.Duo
