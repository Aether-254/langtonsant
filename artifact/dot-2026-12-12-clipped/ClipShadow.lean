import MultiPark

/-!
# Padding a real narrow lane inside the ten-row certificate

A shadow board agrees with the actual one west of the launch line and
inside the real lane up to the target face. All other cells, notably
those padded to width ten, stay white even during unrelated excursions.
The position and heading are never changed.
-/

namespace LangtonsAnt.AxialTen.Clip
open Local (Inside Park park_flip park_west enter_from_west)

def Lane (B H : Int) (p : Point) := B≤p.2 ∧ p.2<B+H

def Open (X B Z H : Int) (p : Point) :=
  p.1<X ∨ (p.1≤Z ∧ Lane B H p)

def shadow (X B Z H : Int) (s : State) : State :=
  {s with board := fun p =>
    if p.1<X ∨ (p.1≤Z ∧ B≤p.2 ∧ p.2<B+H) then s.board p else false}

def Away (X B Z H : Int) (p : Point) :=
  p.1<X ∨ Z<p.1 ∨ ¬Lane B H p

def Clear (X B Z H : Int) (s : State) :=
  X≤s.pos.1 → s.pos.1≤Z → s.pos.2≠B-1 ∧ s.pos.2≠B+H

def Gate (B Z H : Int) (s : State) :=
  Z<s.pos.1 → (step s).pos.1=Z → ¬Lane B H (step s).pos

def Live (T : Table) (X B Z H : Int) (s : State) :=
  (Away X B Z H s.pos ∧ Park T X B (shadow X B Z H s).board) ∨
  (X≤s.pos.1 ∧ Lane B H s.pos ∧ Phase T X B (shadow X B Z H s))

def Target (B Z H : Int) (s : State) := s.pos.1=Z ∧ Lane B H s.pos

variable {X B Z H : Int} {s : State} {T : Table}

theorem consult (ho : Open X B Z H s.pos) :
    (shadow X B Z H s).board s.pos=s.board s.pos := by
  exact ite_eq_left ho

theorem shadow_step (ho : Open X B Z H s.pos) :
    step (shadow X B Z H s)=shadow X B Z H (step s) := by
  have he : flip (shadow X B Z H s).board s.pos=(shadow X B Z H (step s)).board := by
    funext p
    by_cases h : p=s.pos
    · subst p
      simp only [flip,↓reduceIte,consult ho]
      change _ = if s.pos.1<X ∨ (s.pos.1≤Z ∧ B≤s.pos.2 ∧ s.pos.2<B+H) then
        flip s.board s.pos s.pos else false
      unfold Open Lane at ho
      rw [ite_eq_left ho]
      simp [flip]
    · rw [flip_other _ h]
      simp only [shadow,step,flip_other _ h]
  change State.mk (flip _ s.pos) (move s.pos (turn ((shadow X B Z H s).board s.pos) s.dir))
    (turn ((shadow X B Z H s).board s.pos) s.dir) = _
  rw [he,consult ho]
  rfl

theorem hidden_step (ho : ¬Open X B Z H s.pos) :
    (shadow X B Z H (step s)).board=(shadow X B Z H s).board := by
  funext p
  unfold Open Lane at ho
  simp only [shadow,step]
  by_cases h : p=s.pos
  · subst p
    rw [ite_eq_right ho,ite_eq_right ho]
  · rw [flip_other _ h]

theorem hop (s : State) :
    s.pos.1-1≤(step s).pos.1 ∧ s.pos.2-1≤(step s).pos.2 ∧
    (step s).pos.2≤s.pos.2+1 ∧
    ((step s).pos.1=s.pos.1 ∨ (step s).pos.2=s.pos.2) := by
  simp only [step]
  cases turn (s.board s.pos) s.dir <;> simp [move] <;> omega

theorem live_of_phase (hv : Phase T X B (shadow X B Z H s))
    (hy : X≤s.pos.1 → Lane B H s.pos) : Live T X B Z H s := by
  by_cases hx : X≤s.pos.1
  · exact Or.inr ⟨hx,hy hx,hv⟩
  · have hl := Int.lt_of_not_ge hx
    exact Or.inl ⟨Or.inl hl,park_west hv hl⟩

theorem live_clear (h : T.Checked) (hd : X+T.width≤Z)
    (hv : Live T X B Z H s) : ¬Target B Z H s := by
  rintro ⟨hx,hy⟩
  rcases hv with ⟨ha,_⟩|⟨_,_,hp⟩
  · rcases ha with hl|hr|hn
    · omega
    · omega
    · exact hn hy
  · have hh := hp.bound h
    change s.pos.1<X+T.width at hh
    omega

end LangtonsAnt.AxialTen.Clip
