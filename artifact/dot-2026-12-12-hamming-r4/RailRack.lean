import RidgeWall

/-!
# Marks in two columns around a fixed pose

For a board, a reference and a pose, consider all visits whose four
differences split into a pair in a left column and a pair in a right
column, each straddling the height of the head. Apart from four fixed
column indices, every such pair must be a vertical domino. We compare
with a visit minimizing the respective distance, then use the exposed
rim obstruction on the symmetric difference of those two visits.
-/
namespace LangtonsAnt.Hamming.Rails
open Ridge

structure Rack (p : Point) where
  l : Int
  r : Int
  a : Int
  b : Int
  u : Int
  v : Int
  left : l<p.1
  right : p.1<r
  heightL : a<b
  heightR : u<v
  boundsL : a≤p.2 ∧ p.2≤b
  boundsR : u≤p.2 ∧ p.2≤v

def Apart (P Q : Prop) := (P ∧ ¬ Q) ∨ (Q ∧ ¬ P)

theorem diff (u v b : Bool) : u ≠ v ↔ Apart (u≠b) (v≠b) := by
  cases u <;> cases v <;> cases b <;> simp [Apart]

def spin (R : Return) (d : Direction) : Return where
  s := rotateState d R.s
  n := R.n
  pos := R.pos
  head := by rw [rotate_run];simp [rotateState,R.head]
  dir := by rw [rotate_run];simp [rotateState,R.dir]

theorem spin_changed (R : Return) (d : Direction) (q : Point) :
    (spin R d).Changed q ↔ R.Changed (rotatePoint (inverseRotation d) q) := by
  simp only [Return.Changed,spin]
  rw [rotate_run]
  rfl

theorem shelf (R : Return) {a b y : Int} (hab : a<b)
    (hc : R.Changed (a,y))
    (hp : ∀ q, R.Changed q → (q.2=y ∧ (q.1=a ∨ q.1=b)) ∨ y+2≤q.2) :
    b=a+1 := by
  apply Classical.byContradiction
  intro hn
  rcases R.exposed (a:=a) (b:=b) (by omega) hc
    (fun q hq => by have := hp q hq;omega)
    (fun q hq _ => by have := hp q hq;omega) with
    ⟨x,hl,hr,hx⟩|⟨x,hl,hr,hx⟩ <;> have := hp _ hx <;> dsimp only at this <;> omega

private theorem minimize {α : Type} (P : α → Prop) (f : α → Nat) (he : ∃ x, P x) :
    ∃ x, P x ∧ ∀ z, P z → f x ≤ f z := by
  obtain ⟨x,hx⟩ := he
  suffices ∀ n, (∃ z, P z ∧ f z = n) → ∃ a, P a ∧ ∀ z, P z → f a ≤ f z from
    this (f x) ⟨x,hx,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨a,ha,rfl⟩
    by_cases h : ∃ z, P z ∧ f z < f a
    · obtain ⟨z,hz,hl⟩ := h
      exact ih _ hl ⟨z,hz,rfl⟩
    · exact ⟨a,ha,fun z hz => Nat.le_of_not_gt fun hlt => h ⟨z,hz,hlt⟩⟩

namespace Rack
variable {p : Point} {c : Board} {d : Direction} {s : State} {A B : Rack p}

def Cells (A : Rack p) (q : Point) :=
  (q.1=A.l ∧ (q.2=A.a ∨ q.2=A.b)) ∨ (q.1=A.r ∧ (q.2=A.u ∨ q.2=A.v))

def Fit (A : Rack p) (c : Board) (d : Direction) (u : State) :=
  u.pos=p ∧ u.dir=d ∧ ∀ q, u.board q≠c q ↔ A.Cells q

def Found (A : Rack p) (c : Board) (d : Direction) (s : State) :=
  ∃ i, A.Fit c d (run s i)

def Thin (A : Rack p) := A.b=A.a+1 ∧ A.v=A.u+1

theorem earlier {i j : Nat} (ha : A.Fit c d (run s i)) (hb : B.Fit c d (run s j))
    (h : i<j) :
    ∃ R : Return, R.s.pos=p ∧ ∀ q, R.Changed q ↔ Apart (A.Cells q) (B.Cells q) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  rw [run_add] at hb
  refine ⟨⟨run s i,n,by omega,hb.1.trans ha.1.symm,hb.2.1.trans ha.2.1.symm⟩,ha.1,?_⟩
  intro q
  change (run s i).board q≠(run (run s i) n).board q ↔ _
  rw [diff _ _ (c q),ha.2.2 q,hb.2.2 q]

theorem join (hA : A.Found c d s) (hB : B.Found c d s)
    (he : ∃ q, A.Cells q ∧ ¬ B.Cells q) :
    ∃ R : Return, R.s.pos=p ∧ ∀ q, R.Changed q ↔ Apart (A.Cells q) (B.Cells q) := by
  obtain ⟨i,ha⟩ := hA
  obtain ⟨j,hb⟩ := hB
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact earlier ha hb h
  · subst j
    obtain ⟨q,hq,hq'⟩ := he
    exact (hq' ((hb.2.2 q).mp ((ha.2.2 q).mpr hq))).elim
  · obtain ⟨R,hp,hr⟩ := earlier hb ha h
    exact ⟨R,hp,fun q => (hr q).trans or_comm⟩

theorem left_pair (hA : A.Found c d s) (hB : B.Found c d s) (hl : A.l+2≤B.l) :
    A.b=A.a+1 := by
  have := A.left
  have := A.right
  have := B.left
  have := B.right
  have he : A.Cells (A.l,A.b) ∧ ¬ B.Cells (A.l,A.b) :=
    ⟨Or.inl ⟨rfl,Or.inr rfl⟩,fun h => by simp only [Cells] at h;omega⟩
  obtain ⟨R,_,hr⟩ := join hA hB ⟨_,he⟩
  have ht : -A.a = -A.b+1 := by
    apply shelf (spin R .west) (a:=-A.b) (y:=A.l) (by have := A.heightL;omega)
    · rw [spin_changed,hr]
      simpa only [rotatePoint,inverseRotation,Int.neg_neg] using
        (show Apart (A.Cells (A.l,A.b)) (B.Cells (A.l,A.b)) from Or.inl he)
    intro q hq
    rw [spin_changed,hr] at hq
    simp only [rotatePoint,inverseRotation,Apart,Cells] at hq
    omega
  omega

theorem right_pair (hA : A.Found c d s) (hB : B.Found c d s) (hl : B.r+2≤A.r) :
    A.v=A.u+1 := by
  have := A.left
  have := A.right
  have := B.left
  have := B.right
  have he : A.Cells (A.r,A.u) ∧ ¬ B.Cells (A.r,A.u) :=
    ⟨Or.inr ⟨rfl,Or.inl rfl⟩,fun h => by simp only [Cells] at h;omega⟩
  obtain ⟨R,_,hr⟩ := join hA hB ⟨_,he⟩
  apply shelf (spin R .east) (y:=-A.r) A.heightR
  · rw [spin_changed,hr]
    simpa only [rotatePoint,inverseRotation,Int.neg_neg] using
      (show Apart (A.Cells (A.r,A.u)) (B.Cells (A.r,A.u)) from Or.inl he)
  intro q hq
  rw [spin_changed,hr] at hq
  simp only [rotatePoint,inverseRotation,Apart,Cells] at hq
  omega

theorem trim (p : Point) (c : Board) (d : Direction) (s : State) :
    ∃ X : List Int, X.length≤4 ∧
      ∀ A : Rack p, A.Found c d s → A.l ∉ X → A.r ∉ X → A.Thin := by
  by_cases he : ∃ A : Rack p, A.Found c d s
  · obtain ⟨L,hL,hl⟩ := minimize _ (fun A : Rack p => (p.1-A.l).toNat) he
    obtain ⟨U,hU,hu⟩ := minimize _ (fun A : Rack p => (A.r-p.1).toNat) he
    refine ⟨[L.l,L.l-1,U.r,U.r+1],Nat.le_refl 4,?_⟩
    intro A hA ha hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    have := L.left
    have := U.right
    have := A.left
    have := A.right
    exact ⟨left_pair hA hL (by have := hl A hA;omega),
      right_pair hA hU (by have := hu A hA;omega)⟩
  · exact ⟨[],by decide,fun A h => (he ⟨A,h⟩).elim⟩

end Rack
end LangtonsAnt.Hamming.Rails
