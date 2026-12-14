import RailGate
import RailRack

/-!
# A fixed domino label occurs at most once at a fixed pose

Quadrant domination at the head and one of its vertical neighbors
forces both dominoes to be in the same two-row strip. After that,
the two-row gate excludes any inner changed column strictly between
the head and a farther visit.
-/
namespace LangtonsAnt.Hamming.Rails
open Ridge

theorem up_down (R : Return) :
    ∃ j : Int, (R.state j).pos.1 = R.s.pos.1 ∧ (R.state j).pos.2 ≠ R.s.pos.2 := by
  have h := R.neighbor 0 false
  simp only [bead_pos] at h
  have hz : R.state 0=R.s := R.state_nat R.pos
  rw [hz] at h
  refine ⟨0+hop false (axis R.s R.s.pos),?_⟩
  exact (show ∀ z : Point, z=adj R.s.pos false ((bead R.s).port false) →
    z.1=R.s.pos.1 ∧ z.2≠R.s.pos.2 from by
      rintro _ rfl
      simp [adj]
      split <;> omega) _ h

def Frame (p : Point) (a u : Int) (q : Point) :=
  (q.1<p.1 ∧ a≤q.2 ∧ q.2≤a+1) ∨ (p.1<q.1 ∧ u≤q.2 ∧ q.2≤u+1)

theorem middle {R : Return} {p : Point} {a u : Int}
    (hf : ∀ q, R.Changed q → Frame p a u q)
    (j : Int) (h : (R.state j).pos.1=p.1) :
    a≤(R.state j).pos.2 ∧ (R.state j).pos.2≤a+1 ∧
    u≤(R.state j).pos.2 ∧ (R.state j).pos.2≤u+1 := by
  have cap (r : Direction) : ∃ q, Quadrant r (R.state j).pos q ∧ Frame p a u q := by
    obtain ⟨q,hq,he⟩ := R.domination r j
    exact ⟨q,hq,hf q he⟩
  obtain ⟨_,hs,hs'⟩ := cap .south
  obtain ⟨_,he,he'⟩ := cap .east
  obtain ⟨_,hw,hw'⟩ := cap .west
  obtain ⟨_,hn,hn'⟩ := cap .north
  simp only [Quadrant,rotatePoint,Frame] at hs hs' he he' hw hw' hn hn'
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem band_of_frame (R : Return) {p : Point} {a u : Int}
    (hp : R.s.pos=p) (hf : ∀ q, R.Changed q → Frame p a u q) :
    Stay R.s R.n u := by
  have ha : a=u := by
    have hz : R.state 0=R.s := R.state_nat R.pos
    obtain ⟨j,hx,hy⟩ := up_down R
    have h₁ := middle hf 0 (by rw [hz,hp])
    have h₂ := middle hf j (by rw [hx,hp])
    rw [hz] at h₁
    omega
  subst a
  have hb (i : Int) : Band u (R.state i) := by
    obtain ⟨q,hq,he⟩ := R.domination .south i
    obtain ⟨v,hv,hd⟩ := R.domination .north i
    have ha := hf q he
    have hb := hf v hd
    simp only [Frame,Quadrant,rotatePoint] at ha hb hq hv
    unfold Band
    omega
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with heq|hl
  · have hz := hb 0
    have he : R.state 0=R.s := R.state_nat R.pos
    unfold Band at hz ⊢
    rw [heq,R.head]
    rwa [he] at hz
  · rw [← R.state_nat hl]
    exact hb _

theorem no_two_right (R : Return) {a x z : Int} (hs : Stay R.s R.n a)
    (hx : R.s.pos.1<x) (hz : R.s.pos.1<z)
    (hc : R.Changed (x,a)) (hd : R.Changed (z,a)) : x=z := by
  have aux {b c : Int} (hb : R.s.pos.1<b) (hi : b<c)
      (he : R.Changed (b,a)) (hf : R.Changed (c,a)) : False := by
    obtain ⟨i,h⟩ := R.visited hf
    have hp := (R.at_iff _ _).mp h
    exact he (interior_clear hs hb (by rw [R.head];exact hb)
      (Nat.le_of_lt (R.bounds i).2) (by change b < (R.state i).pos.1;rw [hp];exact hi))
  rcases Int.lt_trichotomy x z with h|h|h
  · exact (aux hx h hc hd).elim
  · exact h
  · exact (aux hz h hd hc).elim

namespace Rack
variable {p : Point} {c : Board} {d : Direction} {s : State} {A B : Rack p}

theorem in_frame (ht : A.Thin) {q : Point} (hq : A.Cells q) : Frame p A.a A.u q := by
  have := A.left
  have := A.right
  unfold Thin at ht
  unfold Cells at hq
  unfold Frame
  omega

theorem no_repeat {i j : Nat} (ha : A.Fit c d (run s i)) (hb : B.Fit c d (run s j))
    (ht : A.Thin) (ht' : B.Thin) (hl : A.a=B.a) (hr : A.u=B.u) (h : i<j) : False := by
  obtain ⟨R,hp,hc⟩ := earlier ha hb h
  have hf : ∀ q, R.Changed q → Frame p A.a A.u q := by
    intro q hq
    rcases (hc q).mp hq with ⟨he,_⟩|⟨he,_⟩
    · exact in_frame ht he
    · rw [hl,hr];exact in_frame ht' he
  have hs := band_of_frame R hp hf
  have := A.left
  have := A.right
  have := B.left
  have := B.right
  have hn : A.r≠B.r := by
    intro he
    obtain ⟨q,hq,hd⟩ := quadrant_change R.pos R.head R.dir .north
    have hd' := (hc q).mp hd
    rw [hp] at hq
    simp only [Quadrant,rotatePoint] at hq
    simp only [Apart,Cells] at hd'
    unfold Thin at ht ht'
    omega
  apply hn
  apply no_two_right R hs (by rw [hp];exact A.right) (by rw [hp];exact B.right)
  · rw [hc]
    exact Or.inl ⟨Or.inr ⟨rfl,Or.inl rfl⟩,fun hq => by simp only [Cells] at hq;omega⟩
  · rw [hc]
    exact Or.inr ⟨Or.inr ⟨rfl,Or.inl hr⟩,fun hq => by simp only [Cells] at hq;omega⟩

def label (A : Rack p) := (decide (A.a=p.2),decide (A.u=p.2))

theorem unique {i j : Nat} (ha : A.Fit c d (run s i)) (hb : B.Fit c d (run s j))
    (ht : A.Thin) (ht' : B.Thin) (he : A.label=B.label) : i=j := by
  have := A.boundsL
  have := A.boundsR
  have := B.boundsL
  have := B.boundsR
  simp only [label,Prod.mk.injEq,decide_eq_decide] at he
  have hl : A.a=B.a := by unfold Thin at ht ht';omega
  have hr : A.u=B.u := by unfold Thin at ht ht';omega
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (no_repeat ha hb ht ht' hl hr h).elim
  · exact h
  · exact (no_repeat hb ha ht' ht hl.symm hr.symm h).elim

end Rack
end LangtonsAnt.Hamming.Rails
