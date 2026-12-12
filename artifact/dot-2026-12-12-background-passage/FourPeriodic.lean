import BackgroundPassage
import StripFourEnd

namespace LangtonsAnt.FinitePassage
open EastExcursionReplay

def FourRows (B : Int) (s : State) : Prop :=
  ∀ n, B≤(run s n).pos.2 ∧ (run s n).pos.2≤B+3

private theorem up_pos (s : State) (n : Nat) :
    (run (rotateState .west s) n).pos.2=(run s n).pos.1 := by
  rw [rotate_run]
  rfl

private theorem up_forever {B : Int} {s : State} (h : FourRows B s) :
    StripFour.Forever (-B-3) (rotateState .west s) := by
  intro n
  rw [rotate_run]
  change -B-3≤ -(run s n).pos.2 ∧ -(run s n).pos.2≤-B-3+3
  have := h n
  omega

private theorem stack_count_bound (s : State) (X Z : Int) (n : Nat) :
    (stack X s n).length≤(StripFour.word Z X (rotateState .west s) n).length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [stack,StripFour.word_length_step,up_pos,up_pos]
    by_cases h : (run s n).pos.1<X ∧ X≤(run s (n+1)).pos.1
    · have hx : StripFour.cross X (run s n).pos.1 (run s (n+1)).pos.1 := Or.inl h
      rw [ite_eq_left h,ite_eq_left hx,List.length_cons]
      omega
    · rw [ite_eq_right h]
      split <;> omega

theorem east_entries_four_rows {B : Int} {s : State} (h : FourRows B s) (X : Int) (n : Nat) :
    (eastEntries X s n).length≤21 := by
  rw [← stack_length_eq_entries]
  have hband : StripFour.Band (-B-3) (rotateState .west s) n :=
    fun i _ => up_forever h i
  exact Nat.le_trans (stack_count_bound s X (-B-3) n) (StripFour.crossings hband X)

theorem east_periodic_four_rows {B : Int} {s : State} (hs : FourRows B s)
    (q : Nat) (hq : 0<q) (X₀ : Int) (h₀ : s.pos.1<X₀)
    (hboard : ∀ p : Point, X₀≤p.1 → s.board (addPoint p (q,0))=s.board p)
    (hEast : ∀ X : Int, ∃ T, ∀ n≥T, East X (run s n)) :
    ∃ t P : Nat, ∃ m : Int, 0<P ∧ 0<m ∧ HighwayFrom s t P (m,0) := by
  let A := [B,B+1,B+2,B+3]
  have hA (n : Nat) : (run s n).pos.2∈A := by
    have := hs n
    simp only [A,List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact periodic_background_pumping s A 21 q X₀ h₀ hq hboard hEast (east_entries_four_rows hs) hA

theorem four_rows_periodic {B : Int} {s : State} (hs : FourRows B s)
    (q : Nat) (hq : 0<q)
    (hboard : ∀ p : Point, s.board (addPoint p (q,0))=s.board p) :
    ∃ t P : Nat, ∃ m : Int, 0<P ∧ m≠0 ∧ HighwayFrom s t P (m,0) := by
  rcases StripFour.one_end (rotateState .west s) (-B-3) (up_forever hs) with hw|he
  · let r := rotateState .south s
    have hWest (Y : Int) : ∃ T, ∀ n≥T, East Y (run r n) := by
      obtain ⟨T,hT⟩ := hw (1-Y)
      refine ⟨T,fun n hn => ?_⟩
      have a := hT n hn
      rw [up_pos] at a
      unfold r East
      rw [rotate_run]
      change Y ≤ -(run s n).pos.1
      omega
    have hrs : FourRows (-B-3) r := by
      intro n
      unfold r
      rw [rotate_run]
      change -B-3≤ -(run s n).pos.2 ∧ -(run s n).pos.2≤-B-3+3
      have := hs n
      omega
    have hp (p : Point) : s.board (addPoint p (-(q:Int),0))=s.board p := by
      have hh := hboard (addPoint p (-(q:Int),0))
      have he : addPoint (addPoint p (-(q:Int),0)) (q,0)=p := by
        apply Prod.ext <;> simp only [addPoint,Int.add_zero] <;> omega
      rw [he] at hh
      exact hh.symm
    have hrboard (p : Point) : r.board (addPoint p (q,0))=r.board p := by
      simp only [r,rotateState,inverseRotation,rotatePoint,addPoint,Int.add_zero,Int.neg_add]
      simpa only [addPoint,Int.add_zero] using hp (-p.1,-p.2)
    obtain ⟨t,P,m,hl,hm,hh⟩ := east_periodic_four_rows hrs q hq (r.pos.1+1)
      (by omega) (fun p _ => hrboard p) hWest
    have hout := hh.rotate .south
    change HighwayFrom (rotateState (inverseRotation .south) (rotateState .south s)) t P (-m,0) at hout
    rw [rotateState_inverse] at hout
    exact ⟨t,P,-m,hl,by omega,hout⟩
  · have hEast (Y : Int) : ∃ T, ∀ n≥T, East Y (run s n) := by
      obtain ⟨T,hT⟩ := he Y
      exact ⟨T,fun n hn => by simpa only [East,up_pos] using hT n hn⟩
    obtain ⟨t,P,m,hl,hm,hh⟩ := east_periodic_four_rows hs q hq (s.pos.1+1)
      (by omega) (fun p _ => hboard p) hEast
    exact ⟨t,P,m,hl,by omega,hh⟩

#print axioms east_entries_four_rows
#print axioms east_periodic_four_rows
#print axioms four_rows_periodic

end LangtonsAnt.FinitePassage
