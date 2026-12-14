import ClipPayment
import MoatLocal

/-!
# Consecutive levels already queried around a clean center

Grow an interval of transverse levels containing the center. At each
size from 1 to 10 the clipped certificate forces an earlier query on
one of the two immediately adjacent levels, still within 21 columns
of the *original* center. No step along this interval needs to have
been part of one connected excursion.
-/

namespace LangtonsAnt.AxialTen.Clip
open Local (Close Near Box)

variable {B H : Int} {s : State} {n : Nat}

theorem core_close {p q : Point} (hw : H≤10) (hy : Lane B H p) (hc : Core p.1 B H q) :
    Close p q := by
  unfold Core Lane at hc
  unfold Lane at hy
  unfold Close
  omega

theorem flank_near {p q : Point} (hw : H≤10) (hy : Lane B H p)
    (hl : p.1-21≤q.1) (hu : q.1≤p.1+21) (he : q.2=B-1 ∨ q.2=B+H) :
    Near p q ∧ q.2≠p.2 := by
  unfold Lane at hy
  unfold Near
  omega

/-- No starting position or earlier initially black query near the center.
The center itself need not be initially white on a first query. -/
def Clean (s : State) (n : Nat) : Prop :=
  ¬Close (run s n).pos s.pos ∧
  ∀ i, i<n → Close (run s n).pos (run s i).pos → s.board (run s i).pos=false

theorem adjacent (hc : Clean s n) (hw : H≤10) (hy : Lane B H (run s n).pos) :
    ∃ i, i<n ∧ Near (run s n).pos (run s i).pos ∧
      ((run s i).pos.2=B-1 ∨ (run s i).pos.2=B+H) := by
  rcases payment hw rfl hy with hs|⟨i,hi,hl,hu,ht⟩
  · exact False.elim (hc.1 (core_close hw hy hs))
  have he : (run s i).pos.2=B-1 ∨ (run s i).pos.2=B+H := by
    rcases ht with h|h|⟨h,hb⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [hc.2 _ hi (core_close hw hy ⟨hl,hu,h⟩)] at hb
      contradiction
  exact ⟨i,hi,(flank_near hw hy hl hu he).1,he⟩

/-- All levels other than the center have strictly earlier witnesses. -/
theorem levels (hc : Clean s n) (k : Nat) (hk : k≤10) :
    ∃ B : Int, Lane B (k+1) (run s n).pos ∧
      ∀ y, B≤y → y<B+(k+1 : Int) → y≠(run s n).pos.2 →
        ∃ i, i<n ∧ Near (run s n).pos (run s i).pos ∧ (run s i).pos.2=y := by
  induction k with
  | zero =>
    refine ⟨(run s n).pos.2,by unfold Lane;omega,?_⟩
    intro y hl hu he
    omega
  | succ k ih =>
    obtain ⟨B,hy,all⟩ := ih (by omega)
    obtain ⟨i,hi,hn,h⟩ := adjacent hc (by omega) hy
    unfold Lane at hy
    rcases h with h|h
    · refine ⟨B-1,by unfold Lane;omega,?_⟩
      intro y hl hu he
      by_cases h' : y=B-1
      · exact ⟨i,hi,hn,by omega⟩
      · exact all y (by omega) (by omega) he
    · refine ⟨B,by unfold Lane;omega,?_⟩
      intro y hl hu he
      by_cases h' : y=B+(k+1 : Int)
      · exact ⟨i,hi,hn,by omega⟩
      · exact all y (by omega) (by omega) he

theorem eleven (hc : Clean s n) :
    ∃ B : Int, B≤(run s n).pos.2 ∧ (run s n).pos.2<B+11 ∧
      ∀ y, B≤y → y<B+11 →
        ∃ i, i≤n ∧ Near (run s n).pos (run s i).pos ∧ (run s i).pos.2=y := by
  obtain ⟨B,hy,hh⟩ := levels hc 10 (by omega)
  unfold Lane at hy
  refine ⟨B,by omega,by omega,?_⟩
  intro y hl hu
  by_cases he : y=(run s n).pos.2
  · exact ⟨n,by omega,by unfold Near; omega,he.symm⟩
  obtain ⟨i,hi,hp,hq⟩ := hh y hl (by omega) he
  exact ⟨i,by omega,hp,hq⟩

/-- The same 43-by-43 square contains eleven consecutive levels on
each projection. The two intervals contain the respective center
coordinate, but they do not assert a Cartesian product of visits. -/
theorem both_axes
    (hs : ¬Box (run s n).pos s.pos)
    (hi : ∀ i, i<n → Box (run s n).pos (run s i).pos → s.board (run s i).pos=false) :
    ∃ X Y : Int,
      (X≤(run s n).pos.1 ∧ (run s n).pos.1<X+11) ∧
      (Y≤(run s n).pos.2 ∧ (run s n).pos.2<Y+11) ∧
      (∀ x, X≤x → x<X+11 →
        ∃ i, i≤n ∧ Box (run s n).pos (run s i).pos ∧ (run s i).pos.1=x) ∧
      (∀ y, Y≤y → y<Y+11 →
        ∃ i, i≤n ∧ Box (run s n).pos (run s i).pos ∧ (run s i).pos.2=y) := by
  have hc : Clean s n := by
    constructor
    · intro h
      apply hs
      unfold Close at h
      unfold Box
      omega
    · intro i hit h
      apply hi i hit
      unfold Close at h
      unfold Box
      omega
  have hc' : Clean (rotateState .east s) n := by
    unfold Clean
    simp only [rotate_run]
    simp only [Close,rotateState,rotatePoint,inverseRotation,Int.neg_neg]
    constructor
    · intro h
      apply hs
      unfold Box
      omega
    · intro i hit h
      apply hi i hit
      unfold Box
      omega
  have hh := eleven hc'
  simp only [rotate_run] at hh
  simp only [Near,rotateState,rotatePoint] at hh
  obtain ⟨X,hx₀,hx₁,hx⟩ := hh
  obtain ⟨Y,hy₀,hy₁,hy⟩ := eleven hc
  refine ⟨-X-10,Y,by omega,⟨hy₀,hy₁⟩,?_,?_⟩
  · intro x hl hu
    obtain ⟨i,hit,hp,hq⟩ := hx (-x) (by omega) (by omega)
    exact ⟨i,hit,by unfold Box;omega,by omega⟩
  · intro y hl hu
    obtain ⟨i,hit,hp,hq⟩ := hy y hl hu
    exact ⟨i,hit,by unfold Box;unfold Near at hp;omega,hq⟩

end LangtonsAnt.AxialTen.Clip
