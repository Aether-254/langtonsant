import TenProof

/-!
# Parking the ten-row certificate while another channel is active

Only two immediate neighboring rows are required to be avoided at or
beyond the western face of the channel. The ant may pass arbitrarily
far east on other rows. A parked witness concerns only the board.
-/

namespace LangtonsAnt.AxialTen.Local
open AxialNine (horizontal)

variable {T : Table} {X B : Int} {s : State} {p : Point} {board : Board}

def Inside (B : Int) (p : Point) : Prop := B≤p.2 ∧ p.2<B+10

def RimFree (X B : Int) (s : State) : Prop :=
  X≤s.pos.1 → s.pos.2≠B-1 ∧ s.pos.2≠B+10

def Away (X B : Int) (p : Point) : Prop := p.1<X ∨ ¬ Inside B p

def Park (T : Table) (X B : Int) (board : Board) : Prop :=
  ∃ i c : Nat, i<T.count ∧ c<1024 ∧ Column X B (T.row i).seam c board ∧
    T.Right X B (T.row i).seam (T.row i).right board ∧ (T.row i).west.testBit c

def Ready (T : Table) (X B : Int) (s : State) : Prop :=
  (Away X B s.pos ∧ Park T X B s.board) ∨
  (X≤s.pos.1 ∧ Inside B s.pos ∧ Phase T X B s)

theorem park_west (hv : Phase T X B s) (hx : s.pos.1<X) : Park T X B s.board := by
  cases hv with
  | dock hi hr hc hcol hright hloc =>
    rcases hloc with ⟨_,hw⟩|⟨hx',_⟩
    · rw [←hr] at hw hcol hright
      exact ⟨_,_,hi,hc,hcol,hright,hw⟩
    · omega
  | fly _ _ _ _ hx' _ _ _ _ => omega

theorem ready_of_phase (hv : Phase T X B s) (hy : X≤s.pos.1 → Inside B s.pos) :
    Ready T X B s := by
  by_cases hx : X≤s.pos.1
  · exact Or.inr ⟨hx,hy hx,hv⟩
  · have h := Int.lt_of_not_ge hx
    exact Or.inl ⟨Or.inl h,park_west hv h⟩

theorem park_flip (hp : Park T X B board) (ha : Away X B p) :
    Park T X B (flip board p) := by
  obtain ⟨i,c,hi,hc,hcol,hright,hw⟩ := hp
  unfold Away Inside at ha
  refine ⟨i,c,hi,hc,?_,?_,hw⟩
  · intro y hy
    rw [flip_other _ (by intro he;rw [←he] at ha;dsimp only at ha;omega),hcol y hy]
  · intro x y hx ht hy
    rw [flip_other _ (by intro he;rw [←he] at ha;dsimp only at ha;omega),hright x y hx ht hy]

theorem enter_from_west (hp : Park T X B (step s).board) (hx : s.pos.1<X) :
    Phase T X B (step s) := by
  obtain ⟨i,c,hi,hc,hcol,hright,hw⟩ := hp
  apply Phase.dock hi rfl hc hcol hright
  rcases from_west (s:=s) (X:=X) (L:=(T.row i).seam) (by omega) with h|⟨h,hd⟩
  · exact Or.inl ⟨h,hw⟩
  · exact Or.inr ⟨h,true,hd,hw⟩

private theorem step_close (s : State) :
    ((step s).pos.1=s.pos.1 ∨ (step s).pos.2=s.pos.2) ∧
    s.pos.2-1≤(step s).pos.2 ∧ (step s).pos.2≤s.pos.2+1 := by
  simp only [step]
  cases turn (s.board s.pos) s.dir <;> simp [move] <;> omega

theorem parked_step (hp : Park T X B s.board) (ha : Away X B s.pos)
    (h₀ : RimFree X B s) : Ready T X B (step s) := by
  have hp' : Park T X B (step s).board := park_flip hp ha
  by_cases ho : Away X B (step s).pos
  · exact Or.inl ⟨ho,hp'⟩
  have hs : s.pos.1<X := by
    have := step_close s
    unfold RimFree at h₀
    unfold Away Inside at ho ha
    omega
  apply ready_of_phase (enter_from_west hp' hs)
  intro _
  exact Classical.byContradiction (fun hn => ho (Or.inr hn))

theorem stays (hy : Inside B s.pos) (h₁ : RimFree X B (step s))
    (hx : X≤(step s).pos.1) : Inside B (step s).pos := by
  have := step_close s
  have := h₁ hx
  unfold Inside at *
  omega

theorem stays_from_active (hx : X≤s.pos.1) (hy : Inside B s.pos)
    (h₁ : RimFree X B (step s)) : Inside B (step s).pos := by
  by_cases hx' : X≤(step s).pos.1
  · exact stays hy h₁ hx'
  have := step_close s
  unfold Inside at *
  omega

end LangtonsAnt.AxialTen.Local
