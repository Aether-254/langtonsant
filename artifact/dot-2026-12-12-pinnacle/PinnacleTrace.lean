import WallSound

/-!
A vertical exit in column 8 is not automatically fatal. Two observed
post-exit signatures force a forbidden position after 7 or 10 additional
steps, regardless of the rest of the board. Coordinates use relative
column and weight rather than Cartesian height.
-/
namespace LangtonsAnt.Oblique.Pinnacle
open WidthTen Mirror

def pt (X B x h : Int) : Point := (X+x,B+h-(X+x))

variable {s : State} {X B : Int}

theorem pt_weight (x h : Int) : weight (pt X B x h) = B+h := by
  simp [pt,weight];omega

theorem pt_eq {x h y k : Int} : pt X B x h = pt X B y k ↔ x=y ∧ h=k := by
  simp only [pt,Prod.mk.injEq]
  omega

def Burns (X B : Int) (a : Board) : Prop :=
  a (pt X B 8 10) = false ∧
    (a (pt X B 7 10) = false ∨ a (pt X B 7 9) = true)

private theorem send {i : Nat} {p q : Point} {d e : Direction} {b : Bool}
    (hp : (run s i).pos=p) (hd : (run s i).dir=d)
    (hc : (run s i).board p=b) (ht : turn b d=e) (hm : move p e=q) :
    (run s (i+1)).pos=q ∧ (run s (i+1)).dir=e ∧
    (run s (i+1)).board = flip (run s i).board p := by
  simp only [run_succ,step,hp,hd,hc,ht,hm,and_self]

theorem burn (hp : s.pos = pt X B 8 11) (hd : s.dir = .north)
    (h8 : s.board (pt X B 8 11) = false)
    (h9 : s.board (pt X B 9 12) = false)
    (hv : s.board (pt X B 9 11) = false)
    (h7 : s.board (pt X B 7 11) = false)
    (hb : Burns X B s.board) :
    (run s 7).pos = pt X B 8 12 ∨ (run s 10).pos = pt X B 9 13 := by
  obtain ⟨hdn,hc⟩ := hb
  have e1 := send (s:=s) (i:=0) hp hd h8 (e:=.east) rfl
    (q:=pt X B 9 12) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
  have c1 : (run s 1).board (pt X B 9 12) = false := by
    rw [e1.2.2]
    simp [flip,pt_eq,h9]
  have e2 := send e1.1 e1.2.1 c1 (e:=.south) rfl
    (q:=pt X B 9 11) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
  have c2 : (run s 2).board (pt X B 9 11) = false := by
    rw [e2.2.2,e1.2.2]
    simp [flip,pt_eq,hv]
  have e3 := send e2.1 e2.2.1 c2 (e:=.west) rfl
    (q:=pt X B 8 10) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
  have c3 : (run s 3).board (pt X B 8 10) = false := by
    rw [e3.2.2,e2.2.2,e1.2.2]
    simp [flip,pt_eq,hdn]
  have e4 := send e3.1 e3.2.1 c3 (e:=.north) rfl
    (q:=pt X B 8 11) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
  have c4 : (run s 4).board (pt X B 8 11) = true := by
    rw [e4.2.2,e3.2.2,e2.2.2,e1.2.2]
    simp [flip,pt_eq,h8]
  have e5 := send e4.1 e4.2.1 c4 (e:=.west) rfl
    (q:=pt X B 7 10) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
  by_cases h : s.board (pt X B 7 10) = false
  · left
    have c5 : (run s 5).board (pt X B 7 10) = false := by
      rw [e5.2.2,e4.2.2,e3.2.2,e2.2.2,e1.2.2]
      simp [flip,pt_eq,h]
    have e6 := send e5.1 e5.2.1 c5 (e:=.north) rfl
      (q:=pt X B 7 11) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
    have c6 : (run s 6).board (pt X B 7 11) = false := by
      rw [e6.2.2,e5.2.2,e4.2.2,e3.2.2,e2.2.2,e1.2.2]
      simp [flip,pt_eq,h7]
    have e7 := send e6.1 e6.2.1 c6 (e:=.east) rfl
      (q:=pt X B 8 12) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
    exact e7.1
  · right
    have h' := hc.resolve_left h
    have c5 : (run s 5).board (pt X B 7 10) = true := by
      rw [e5.2.2,e4.2.2,e3.2.2,e2.2.2,e1.2.2]
      simp [flip,pt_eq,h]
    have e6 := send e5.1 e5.2.1 c5 (e:=.south) rfl
      (q:=pt X B 7 9) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
    have c6 : (run s 6).board (pt X B 7 9) = true := by
      rw [e6.2.2,e5.2.2,e4.2.2,e3.2.2,e2.2.2,e1.2.2]
      simp [flip,pt_eq,h']
    have e7 := send e6.1 e6.2.1 c6 (e:=.east) rfl
      (q:=pt X B 8 10) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
    have c7 : (run s 7).board (pt X B 8 10) = true := by
      rw [e7.2.2,e6.2.2,e5.2.2,e4.2.2,e3.2.2,e2.2.2,e1.2.2]
      simp [flip,pt_eq,hdn]
    have e8 := send e7.1 e7.2.1 c7 (e:=.north) rfl
      (q:=pt X B 8 11) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
    have c8 : (run s 8).board (pt X B 8 11) = false := by
      rw [e8.2.2,e7.2.2,e6.2.2,e5.2.2,e4.2.2,e3.2.2,e2.2.2,e1.2.2]
      simp [flip,pt_eq,h8]
    have e9 := send e8.1 e8.2.1 c8 (e:=.east) rfl
      (q:=pt X B 9 12) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
    have c9 : (run s 9).board (pt X B 9 12) = true := by
      rw [e9.2.2,e8.2.2,e7.2.2,e6.2.2,e5.2.2,e4.2.2,e3.2.2,e2.2.2,e1.2.2]
      simp [flip,pt_eq,h9]
    have e10 := send e9.1 e9.2.1 c9 (e:=.north) rfl
      (q:=pt X B 9 13) (by apply Prod.ext <;> simp only [pt,move] <;> omega)
    exact e10.1

end LangtonsAnt.Oblique.Pinnacle
