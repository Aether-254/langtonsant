import RampReplay

namespace LangtonsAnt.Oblique.Ramp
open WidthTen
open Mirror (move_x)

private theorem pass_sound {o : Bool} {S a : Nat} {L : Lanes} {y : Int} {d : Direction}
    (h : pass o S L y d = true) (hA : S.testBit a = true) (ha : a < 2048)
    (hy : 0 ≤ y ∧ y ≤ 10)
    (hv : 0 ≤ y + dy (turn (a.testBit y.toNat) d) ∧ y + dy (turn (a.testBit y.toNat) d) ≤ 10)
    (hz : 0 ≤ (pairStep a y d).2.1 ∧ (pairStep a y d).2.1 ≤ 10) :
    let r := pairStep a y d
    r.1 < 2048 ∧ (L.target r.2.2 (r.2.1+offset o)).testBit r.1 = true := by
  cases o
  · simp only [offset,Bool.false_eq_true,ite_false,Int.add_zero]
    exact transfer_sound h hA ha hy hv hz
  · exact Mirror.pass_sound h hA ha hy hv hz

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

def Waiting (o : Bool) (X B : Int) (r : Row) (a : Nat) (s : State) : Prop :=
  r.l.w.testBit a = true ∧
    (s.pos.1 < X ∨ (s.pos.1 = X ∧ s.dir = .east ∧ weight s.pos-B+offset o ∈ launches))

def Away (o : Bool) (X B : Int) (r : Row) (a : Nat) (s : State) : Prop :=
  s.pos.1 = X+1 ∧ s.dir = .east ∧ (r.l.east (weight s.pos-B+offset o)).testBit a = true

def Located (o : Bool) (D : Row → Prop) (X B : Int) (s : State) : Prop :=
  ∃ r a, D r ∧ a < 2048 ∧ ColMask X B s.board a ∧ Tape o (X+1) B s.board r.z ∧
    (Waiting o X B r a s ∨ Away o X B r a s)

theorem column_pair {o : Bool} {D : Row → Prop} {X B : Int} {a A : Nat} {s : State} {r : Row}
    (hr : D r) (hA : A.testBit a = true) (ha : a < 2048)
    (hc : ColMask X B s.board a) (hz : Tape o (X+1) B s.board r.z)
    (hx : s.pos.1 = X) (hd : s.dir.horizontal = true) (hg : Wall.Guarded X B 1 s)
    (ht : pass o A r.l (weight s.pos-B) s.dir = true) :
    Located o D X B (run s 2) := by
  have hm : (step s).pos.1 = X := by
    change (move s.pos (turn (s.board s.pos) s.dir)).1 = X
    rw [move_x,hx]
    cases h : s.dir <;> rw [h] at hd <;> first | contradiction | cases s.board s.pos <;> exact Int.add_zero X
  have guard := hg.first_two (by decide) hx
  have h₀ : Mirror.Bounded B s := guard 0 (by decide)
  have h₁ : Mirror.Bounded B (step s) := guard 1 (by decide)
  have h₂ : Mirror.Bounded B (step (step s)) := guard 2 (by decide)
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
  unfold Mirror.Bounded at h₀ h₁ h₂
  obtain ⟨hv,hc',hx',hy',hd',hh,_,hbound⟩ :=
    WidthTen.pair_step hc₀ hz₀ hx hd h₀ (by rw [he₁.pos]; exact h₁) (by rw [he₂.pos]; exact h₂)
  obtain ⟨ha',hA'⟩ := pass_sound ht hA ha (by omega) hv hbound
  have hz₁ : Tape o (X+1) B (step s).board r.z := hz.west (by omega)
  have hz₂ : Tape o (X+1) B (step (step s)).board r.z := hz₁.west (by omega)
  refine ⟨_,_,hr,ha',?_,hz₂,?_⟩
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

#print axioms column_pair
end LangtonsAnt.Oblique.Ramp
