import ClipGaps
import StripOccupancy

/-!
# A deficient local projection forces both colors at both ends

At a query away from the first and last queried positions, a hole in
the eleven-level conclusion forces witnesses of both initial colors
strictly earlier and both terminal colors strictly later. Reflection
changes the chosen color. Time reversal uses exactly the n queried
positions and the board *after* the n-th update.
-/

namespace LangtonsAnt.AxialTen.Clip
open Local (Close Near)
open StripRow (view view_run signed point tint backward backward_pos)
open Mouth.Pocket.Ten (trace)

variable {s : State} {i n : Nat}

def Projects (s : State) (n : Nat) (p : Point) : Prop :=
  ∃ Y : Int, Y≤p.2 ∧ p.2<Y+11 ∧
    ∀ y, Y≤y → y<Y+11 → ∃ j, j<n ∧ Near p (trace s j) ∧ (trace s j).2=y

def Before (s : State) (i : Nat) : Prop :=
  ∀ b : Bool, ∃ j, j<i ∧ Close (trace s i) (trace s j) ∧ s.board (trace s j)=b

def After (s : State) (n i : Nat) : Prop :=
  ∀ b : Bool, ∃ j, i<j ∧ j<n ∧ Close (trace s i) (trace s j) ∧
    (run s n).board (trace s j)=b

theorem mono_prior {b : Bool} (hs : ¬Close (trace s i) s.pos)
    (hc : ∀ j, j<i → Close (trace s i) (trace s j) → s.board (trace s j)=b) :
    Projects s (i+1) (trace s i) := by
  cases b with
  | false =>
    obtain ⟨Y,hl,hu,h⟩ := eleven (s:=s) (n:=i) ⟨hs,hc⟩
    refine ⟨Y,hl,hu,?_⟩
    intro y hl' hu'
    obtain ⟨j,hj,hh,he⟩ := h y hl' hu'
    exact ⟨j,by omega,hh,he⟩
  | true =>
    have h : Clean (view false false s) i := by
      unfold Clean
      simp only [view_run]
      simp only [view,Close,point,signed,tint,↓reduceIte,Bool.not_false,Bool.false_eq_true,Int.neg_neg]
      constructor
      · intro hh
        exact hs (by unfold Close trace;omega)
      · intro j hj hh
        have hh' := hc j hj (by unfold Close trace;omega)
        change (!s.board (trace s j))=false
        rw [hh']
        rfl
    have ht := eleven h
    simp only [view_run] at ht
    simp only [view,Near,point,signed,↓reduceIte,Bool.not_false,Bool.false_eq_true] at ht
    obtain ⟨Y,hl,hu,hy⟩ := ht
    refine ⟨Y,hl,hu,?_⟩
    intro y hl' hu'
    obtain ⟨j,hj,hh,he⟩ := hy y hl' hu'
    exact ⟨j,by omega,by unfold Near trace;omega,he⟩

theorem two_prior (hi : i<n) (hs : ¬Close (trace s i) s.pos)
    (hp : ¬Projects s n (trace s i)) : Before s i := by
  intro b
  apply Classical.byContradiction
  intro h
  have hc : ∀ j, j<i → Close (trace s i) (trace s j) → s.board (trace s j)=(!b) := by
    intro j hj hh
    have hn : s.board (trace s j)≠b := fun he => h ⟨j,hj,hh,he⟩
    cases b <;> cases h' : s.board (trace s j) <;> simp_all
  obtain ⟨Y,hl,hu,hY⟩ := mono_prior hs hc
  apply hp
  refine ⟨Y,hl,hu,?_⟩
  intro y hl' hu'
  obtain ⟨j,hj,hh,he⟩ := hY y hl' hu'
  exact ⟨j,by omega,hh,he⟩

theorem backward_board (s : State) (hn : 0<n) :
    (backward s n).board=(run s n).board := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rfl

theorem reversed (s : State) (hi : i<n) :
    trace (backward s n) (n-1-i)=trace s i := by
  unfold trace
  rw [backward_pos s (by omega),show n-1-(n-1-i)=i by omega]

theorem two_later (hi : i<n) (he : ¬Close (trace s i) (trace s (n-1)))
    (hp : ¬Projects s n (trace s i)) : After s n i := by
  have hr := reversed s hi
  have he' : ¬Close (trace (backward s n) (n-1-i)) (backward s n).pos := by
    rw [hr]
    exact he
  have hp' : ¬Projects (backward s n) n (trace (backward s n) (n-1-i)) := by
    rw [hr]
    rintro ⟨Y,hl,hu,h⟩
    apply hp
    refine ⟨Y,hl,hu,?_⟩
    intro y hl' hu'
    obtain ⟨j,hj,hh,hy⟩ := h y hl' hu'
    have hj' : trace (backward s n) j=trace s (n-1-j) := backward_pos s hj
    rw [hj'] at hh hy
    exact ⟨_,by omega,hh,hy⟩
  intro b
  obtain ⟨j,hj,hh,hb⟩ := two_prior (n:=n) (by omega) he' hp' b
  have hj' : trace (backward s n) j=trace s (n-1-j) := backward_pos s (by omega)
  rw [hr,hj'] at hh
  rw [backward_board s (by omega),hj'] at hb
  exact ⟨n-1-j,by omega,by omega,hh,hb⟩

/-- Endpoint colors are measured on the two fixed boards, not as
colors read at the witness times. -/
theorem four_colors (hi : i<n)
    (hs : ¬Close (trace s i) s.pos) (he : ¬Close (trace s i) (trace s (n-1)))
    (hp : ¬Projects s n (trace s i)) : Before s i ∧ After s n i :=
  ⟨two_prior hi hs hp,two_later hi he hp⟩

end LangtonsAnt.AxialTen.Clip
