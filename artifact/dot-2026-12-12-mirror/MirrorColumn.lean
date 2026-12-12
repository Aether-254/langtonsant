import MirrorReplay

namespace LangtonsAnt.Oblique.Mirror
open WidthTen

/-- Forget the board away from a single column. This allows us to use
the existing two-step theorem with a zero-filled proxy to the east,
without asserting finite support of the reflected board. -/
private structure Agree (X : Int) (s t : State) : Prop where
  pos : s.pos = t.pos
  dir : s.dir = t.dir
  col : ∀ p : Point, p.1 = X → s.board p = t.board p

private theorem Agree.next {X : Int} {s t : State} (h : Agree X s t) (hx : t.pos.1 = X) :
    Agree X (step s) (step t) := by
  have he : (step s).dir = (step t).dir := by
    change turn (s.board s.pos) s.dir = turn (t.board t.pos) t.dir
    rw [h.pos,h.dir,h.col _ hx]
  refine ⟨?_,he,?_⟩
  · change move s.pos (step s).dir = move t.pos (step t).dir
    rw [he,h.pos]
  · intro p hp
    change flip s.board s.pos p = flip t.board t.pos p
    rw [h.pos]
    by_cases hq : p = t.pos
    · subst p; simp [h.col t.pos hx]
    · rw [flip_other _ hq,flip_other _ hq,h.col _ hp]

private theorem horizontal_pair {X : Int} {s : State} (hx : s.pos.1 = X)
    (hd : s.dir.horizontal = true) :
    (step s).pos.1 = X ∧ X-1 ≤ (step (step s)).pos.1 ∧ (step (step s)).pos.1 ≤ X+1 := by
  have hm : (step s).pos.1 = X := by
    change (move s.pos (turn (s.board s.pos) s.dir)).1 = X
    rw [move_x,hx]
    cases h : s.dir <;> rw [h] at hd <;> first | contradiction | cases s.board s.pos <;> exact Int.add_zero X
  refine ⟨hm,?_⟩
  have he : (step (step s)).pos.1 = (step s).pos.1 + dx (step (step s)).dir :=
    move_x _ _
  cases hv : (step (step s)).dir <;> rw [hv] at he <;> simp only [dx] at he <;> omega

def Waiting (X B : Int) (r : Row) (a : Nat) (s : State) : Prop :=
  r.l.w.testBit a = true ∧
    (s.pos.1 < X ∨ (s.pos.1 = X ∧ s.dir = .east ∧ weight s.pos-B+1 ∈ launches))

def Away (X B : Int) (r : Row) (a : Nat) (s : State) : Prop :=
  s.pos.1 = X+1 ∧ s.dir = .east ∧ (r.l.east (weight s.pos-B+1)).testBit a = true

def Located (D : Row → Prop) (X B : Int) (s : State) : Prop :=
  ∃ r a, D r ∧ a < 2048 ∧ ColMask X B s.board a ∧ Tape (X+1) B s.board r.z ∧
    (Waiting X B r a s ∨ Away X B r a s)

theorem column_pair_short {D : Row → Prop} {X B : Int} {a A : Nat} {s : State} {r : Row}
    (hr : D r) (hA : A.testBit a = true) (ha : a < 2048)
    (hc : ColMask X B s.board a) (hz : Tape (X+1) B s.board r.z)
    (hx : s.pos.1 = X) (hd : s.dir.horizontal = true) (hg : ∀ j : Nat, j ≤ 2 → Bounded B (run s j))
    (ht : pass A r.l (weight s.pos-B) s.dir = true) :
    Segment X s 2 ∧ Located D X B (run s 2) := by
  obtain ⟨hm,_,_⟩ := horizontal_pair hx hd
  have hs₂ := segment_two (s := s) (X := X) (by omega) (by omega)
  have h₀ : Bounded B s := hg 0 (by decide)
  have h₁ : Bounded B (step s) := hg 1 (by decide)
  have h₂ : Bounded B (step (step s)) := hg 2 (by decide)
  let t : State := {s with board := fun p => if p.1 = X then s.board p else false}
  have he : Agree X t s := ⟨rfl,rfl,fun p hp => ite_eq_left hp⟩
  have he₁ := he.next hx
  have he₂ := he₁.next hm
  have hc₀ : ColMask X B t.board a := by
    intro p hp h₁ h₂
    rw [he.col _ hp,hc p hp h₁ h₂]
  have hz₀ : CellMask (X+1) B t.board 0 := by
    intro p hp _ _
    change (if p.1 = X then s.board p else false) = _
    rw [ite_eq_right (by omega : p.1 ≠ X)]
    simp
  unfold Bounded at h₀ h₁ h₂
  obtain ⟨hv,hc',hx',hy',hd',hh,_,hbound⟩ :=
    WidthTen.pair_step hc₀ hz₀ hx hd h₀ (by rw [he₁.pos]; exact h₁) (by rw [he₂.pos]; exact h₂)
  obtain ⟨ha',hA'⟩ := pass_sound ht hA ha (by omega) hv hbound
  have hz₁ : Tape (X+1) B (step s).board r.z := hz.west (by omega)
  have hz₂ : Tape (X+1) B (step (step s)).board r.z := hz₁.west (by omega)
  refine ⟨hs₂,_,_,hr,ha',?_,hz₂,?_⟩
  · intro p hp h₁ h₂
    change (step (step s)).board p = _
    rw [← he₂.col p hp]
    exact hc' p hp h₁ h₂
  rw [he₂.pos] at hx' hy'
  rw [he₂.dir] at hd'
  rw [he.pos,he.dir] at hx' hy' hd' hh
  rw [← hd'] at hx' hh hA'
  rw [← hy'] at hA'
  cases h : (step (step s)).dir <;> rw [h] at hh hx' hA'
  · contradiction
  · exact Or.inr ⟨hx',h,hA'⟩
  · contradiction
  · change (step (step s)).pos.1 = X + (-1) at hx'
    exact Or.inl ⟨hA',Or.inl (show (step (step s)).pos.1 < X by omega)⟩

theorem column_pair {D : Row → Prop} {X B : Int} {a A : Nat} {s : State} {r : Row}
    (hr : D r) (hA : A.testBit a = true) (ha : a < 2048)
    (hc : ColMask X B s.board a) (hz : Tape (X+1) B s.board r.z)
    (hx : s.pos.1 = X) (hd : s.dir.horizontal = true) (hg : Guard X B s)
    (ht : pass A r.l (weight s.pos-B) s.dir = true) :
    Segment X s 2 ∧ Located D X B (run s 2) := by
  obtain ⟨hm,hl,hu⟩ := horizontal_pair hx hd
  have hs₂ := segment_two (s := s) (X := X) (by omega) (by omega)
  have h₀ : Bounded B s := hg 0 (fun i hi => by omega) (show X-1 ≤ s.pos.1 by omega) (show s.pos.1 ≤ X+11 by omega)
  have h₁ : Bounded B (step s) := hg 1 (fun i hi => hs₂ i (by omega))
    (show X-1 ≤ (step s).pos.1 by omega) (show (step s).pos.1 ≤ X+11 by omega)
  have h₂ : Bounded B (step (step s)) := hg 2 hs₂ hl (show (step (step s)).pos.1 ≤ X+11 by omega)
  apply column_pair_short (s := s) hr hA ha hc hz hx hd _ ht
  intro j hj
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂

#print axioms column_pair_short
#print axioms column_pair
end LangtonsAnt.Oblique.Mirror
