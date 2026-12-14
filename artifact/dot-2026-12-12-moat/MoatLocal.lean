import MoatPayment

/-!
# Eleven residues near any query, with no directional or entrance premise
-/

namespace LangtonsAnt.AxialTen.Local

def Near (p q : Point) : Prop :=
  p.1-21≤q.1 ∧ q.1≤p.1+21 ∧ p.2-10≤q.2 ∧ q.2≤p.2+10

def Close (p q : Point) : Prop :=
  p.1-21≤q.1 ∧ q.1≤p.1+21 ∧ p.2-9≤q.2 ∧ q.2≤p.2+9

theorem core_close {B : Int} {p q : Point} (hp : Inside B p) (hq : Core p.1 B q) :
    Close p q := by
  unfold Core Inside at hq
  unfold Inside at hp
  unfold Close
  omega

theorem flank_near {B : Int} {p q : Point} (hp : Inside B p)
    (hl : p.1-21≤q.1) (hu : q.1≤p.1+21) (hw : q.2=B-1 ∨ q.2=B+10) :
    Near p q ∧ q.2≠p.2 := by
  unfold Inside at hp
  unfold Near
  omega

/-- Same time n and center for all residues. Unless the start or some
strictly earlier query at an initially black site is very close, each
other transverse residue has already been queried in the nearby box. -/
theorem nearby (s : State) (n : Nat) :
    Close (run s n).pos s.pos ∨
    (∃ i, i<n ∧ Close (run s n).pos (run s i).pos ∧ s.board (run s i).pos=true) ∨
    (∀ r : Int, (run s n).pos.2%11≠r%11 →
      ∃ i, i<n ∧ Near (run s n).pos (run s i).pos ∧ (run s i).pos.2%11=r%11) := by
  by_cases hs : Close (run s n).pos s.pos
  · exact Or.inl hs
  right
  by_cases hi : ∃ i, i<n ∧ Close (run s n).pos (run s i).pos ∧ s.board (run s i).pos=true
  · exact Or.inl hi
  right
  intro r hr
  let k := ((run s n).pos.2-r)%11
  let B := (run s n).pos.2-k+1
  have hy : Inside B (run s n).pos := by unfold Inside B k;omega
  rcases payment rfl hy with hx|⟨i,hit,hl,hu,hx⟩
  · exact False.elim (hs (core_close hy hx))
  rcases hx with hx|hx|⟨hx,hb⟩
  · exact ⟨i,hit,(flank_near hy hl hu (Or.inl hx)).1,by unfold B k at hx;omega⟩
  · exact ⟨i,hit,(flank_near hy hl hu (Or.inr hx)).1,by unfold B k at hx;omega⟩
  · exact False.elim (hi ⟨i,hit,core_close hy ⟨hl,hu,hx⟩,hb⟩)

def Box (p q : Point) : Prop :=
  p.1-21≤q.1 ∧ q.1≤p.1+21 ∧ p.2-21≤q.2 ∧ q.2≤p.2+21

/-- In a seed-free square away from the starting point the two axes
separately see all eleven residues by the first query at its center.
The witnesses for the two axes can be different. -/
theorem both_axes {s : State} {n : Nat}
    (hs : ¬Box (run s n).pos s.pos)
    (hi : ∀ i, i<n → Box (run s n).pos (run s i).pos → s.board (run s i).pos=false) :
    ∀ r : Int,
      (∃ i, i≤n ∧ Box (run s n).pos (run s i).pos ∧ (run s i).pos.1%11=r%11) ∧
      (∃ j, j≤n ∧ Box (run s n).pos (run s j).pos ∧ (run s j).pos.2%11=r%11) := by
  intro r
  constructor
  · by_cases he : (run s n).pos.1%11=r%11
    · exact ⟨n,by omega,by unfold Box;omega,he⟩
    have h := nearby (rotateState .east s) n
    simp only [rotate_run] at h
    simp only [Close,Near,rotateState,rotatePoint,inverseRotation,Int.neg_neg] at h
    rcases h with h|⟨i,hit,hx,hb⟩|h
    · exact False.elim (hs (by unfold Box;omega))
    · rw [hi i hit (by unfold Box;omega)] at hb
      contradiction
    · obtain ⟨i,hit,hx,hr⟩ := h (-r) (by omega)
      exact ⟨i,by omega,by unfold Box;omega,by omega⟩
  · by_cases he : (run s n).pos.2%11=r%11
    · exact ⟨n,by omega,by unfold Box;omega,he⟩
    rcases nearby s n with h|⟨i,hit,hx,hb⟩|h
    · exact False.elim (hs (by unfold Box;unfold Close at h;omega))
    · rw [hi i hit (by unfold Box;unfold Close at hx;omega)] at hb
      contradiction
    · obtain ⟨j,hjt,hy,hr⟩ := h r he
      exact ⟨j,by omega,by unfold Box;unfold Near at hy;omega,hr⟩

end LangtonsAnt.AxialTen.Local
