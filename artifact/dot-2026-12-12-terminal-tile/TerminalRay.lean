import TerminalMirror
import FlightBudget
import PeriodicWord

/-!
# A length-five inverse formula

On the selected terminal tile the visible board is uniquely determined
by the period's positions. Starting at a cell r, take the XOR of the
visit parities at r+v, ..., r+5v. The sixth column-block is already
outside the previously inked half-plane. No independent initial color
choice is needed at a first visit.
-/

namespace LangtonsAnt.FreshPieces
open EastExcursionReplay

variable {s : State} {P e k : Nat} {X y : Int} {r v : Point}

def rayInk (s : State) (P : Nat) (v : Point) : Nat → Point → Bool
  | 0, _ => false
  | k+1, r =>
    let q := addPoint r v
    rayInk s P v k q ^^ decide ((earlierVisits s P q).length % 2 = 1)

theorem EasternTile.reconstruct (a : EasternTile s X P v) (hv : 0≤v.1)
    (hr : X≤r.1)
    (hwhite : ∀ p : Point, r.1+(k:Int)*v.1≤p.1 → s.board p=false) :
    s.board r=rayInk s P v k r := by
  induction k generalizing r with
  | zero =>
    rw [rayInk]
    exact hwhite r (by simp)
  | succ k ih =>
    have hs : s.board (addPoint r v)=rayInk s P v k (addPoint r v) := by
      apply ih (show X≤(addPoint r v).1 by simp only [addPoint]; omega)
      intro p hp
      apply hwhite p
      simp only [addPoint] at hp
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
    rw [←a.mirror.2.2 r hr,board_visit_parity,hs,rayInk]

theorem LightTerminal.ray_five (a : LightTerminal s P X e)
    (h : HighwayFrom s 0 P (3,y)) (hr : X≤r.1) :
    (run s (e+1)).board r=rayInk (run s (e+1)) P (3,y) 5 r := by
  refine (a.tile h).reconstruct (by decide : (0:Int)≤3) hr ?_
  intro p hp
  apply Bool.eq_false_iff.mpr
  intro hb
  have hbound := (a.ink h (by simp only at hp; omega : X≤p.1) hb).1
  simp only at hp
  omega

theorem rayInk.hit (h : rayInk s P v k r=true) :
    ∃ (j i : Nat), 1≤j ∧ j≤k ∧ i<P ∧
      (run s i).pos=addPoint r (scalePoint v (j:Int)) := by
  induction k generalizing r with
  | zero => contradiction
  | succ k ih =>
    rw [rayInk] at h
    let p := addPoint r v
    by_cases ho : (earlierVisits s P p).length%2=1
    · have hh : ∃ i, i∈earlierVisits s P p := by
        cases he : earlierVisits s P p with
        | nil => simp [he] at ho
        | cons i is => exact ⟨i,by simp⟩
      obtain ⟨i,hi⟩ := hh
      obtain ⟨ht,hp⟩ := (mem_earlierVisits _ _ _ _).mp hi
      exact ⟨1,i,by omega,by omega,ht,by simpa [p,scalePoint] using hp⟩
    have hprev : rayInk s P v k p=true := by
      change (rayInk s P v k p ^^ decide ((earlierVisits s P p).length%2=1))=true at h
      simpa [ho] using h
    obtain ⟨j,i,h₁,h₂,h₃,h₄⟩ := ih hprev
    refine ⟨j+1,i,by omega,by omega,h₃,?_⟩
    rw [h₄]
    apply Prod.ext <;> simp only [p,addPoint,scalePoint,Int.natCast_succ,
      Int.add_mul,Int.one_mul] <;> omega

/-- In particular the initial ink is confined to a tapered finite
set, with sharper bounds at larger eastward distance. -/
theorem LightTerminal.ink_window (a : LightTerminal s P X e)
    (h : HighwayFrom s 0 P (3,y)) (hr : X≤r.1)
    (hb : (run s (e+1)).board r=true) :
    ∃ j : Nat, 1≤j ∧ j≤5 ∧ r.1+3*(j:Int)≤X+15 ∧
      -(P:Int) ≤ 4*(r.2-(run s (e+1)).pos.2)+ (4*(j:Int)-2)*y ∧
      4*(r.2-(run s (e+1)).pos.2)+ (4*(j:Int)-2)*y ≤ (P:Int) := by
  rw [a.ray_five h hr] at hb
  obtain ⟨j,i,hj,hj',hi,hpos⟩ := rayInk.hit hb
  rw [←run_add] at hpos
  have hh := (a.terminal i (by omega)).2
  have hu := period_segment_projection h .east (t:=e+1) (i:=i) (Nat.zero_le _) (by omega)
  have hl := period_segment_projection h .west (t:=e+1) (i:=i) (Nat.zero_le _) (by omega)
  rw [hpos] at hh hu hl
  simp only [rotatePoint,addPoint,scalePoint] at hh hu hl
  refine ⟨j,hj,hj',by omega,?_⟩
  rw [show (4*(j:Int)-2)*y=4*((j:Int)*y)-2*y by rw [Int.sub_mul,Int.mul_assoc]]
  omega

theorem LightTerminal.rect (a : LightTerminal s P X e)
    (h : HighwayFrom s 0 P (3,y)) (hP : P≤134) (hy : -3≤y ∧ y≤3)
    (hr : X≤r.1) (hb : (run s (e+1)).board r=true) :
    r.1≤X+12 ∧ -47≤r.2-(run s (e+1)).pos.2 ∧ r.2-(run s (e+1)).pos.2≤47 := by
  obtain ⟨j,hj,hj',hx,hl,hu⟩ := a.ink_window h hr hb
  have hs : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega

#print axioms EasternTile.reconstruct
#print axioms LightTerminal.ray_five
#print axioms rayInk.hit
#print axioms LightTerminal.ink_window
#print axioms LightTerminal.rect

end LangtonsAnt.FreshPieces
