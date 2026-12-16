import SnowOne

/-!
# Three revisits on a tight prefix

The fuel counts the 50 queries at times 0 through 49. The
allowance counts revisits, not their distinct locations.
Subtrees are checked independently to reduce peak memory.
Their roots use exactly the pose, history, row and allowance
computed by the previously proved scan.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze.One
open Survey

private structure Node where
  x : Row
  u : Nat
  p : Pose
  vs : List Point

private def down (q : Node) (y : Row) (u : Nat) (b : Bool) : Node :=
  ⟨y,u,travel q.p b,q.p.1::q.vs⟩

private def Confirm (m : Nat) (q : Node) :=
  reject m q.x q.u q.p q.vs=true

private def Edge (m : Nat) (q : Node) (u : Nat) (b : Bool) :=
  link (reject m) q.x u q.p q.vs b=true

private theorem viaEdge (m : Nat) (q : Node) (u : Nat) (b : Bool) (y : Row)
    (he : exitRow q.x b=some y) (h : Confirm m (down q y u b)) :
    Edge m q u b := by
  unfold Edge link
  rw [he]
  change (if toll q.x b+y.credit=7+q.x.credit then
    reject m y u (travel q.p b) (q.p.1::q.vs) else true)=true
  split
  · exact h
  · rfl

private theorem both (m : Nat) (q : Node) (hc : q.x.cue=[])
    (hr : Edge m q q.u false) (hl : Edge m q q.u true) : Confirm (m+1) q := by
  unfold Edge at hr hl
  simp [Confirm,reject,hc,hr,hl]

private theorem forced (m : Nat) (q : Node) (hc : q.x.cue≠[])
    (hh : Edge m q (q.u-1) (!bits q.x.cue 0)) : Confirm (m+1) q := by
  unfold Edge at hh
  simp [Confirm,reject,hc,hh]

set_option maxHeartbeats 12000000
set_option maxRecDepth 2048

private def x0 : Node := ⟨root,3,((0,0),.north),[]⟩
private def x1 : Node := down x0 ⟨[false],19,2,0,[]⟩ 3 false
private def x2 : Node := down x1 ⟨[false,false],15,3,4,[]⟩ 3 false
private def x3 : Node := down x2 ⟨[false,false,false],11,5,4,[]⟩ 3 false
private def x4 : Node := down x3 ⟨[false,false,false,false],7,0,7,[false,false,false,false]⟩ 3 false
private def x5 : Node := down x4 ⟨[false,false,false,true],14,9,4,[]⟩ 2 true
private def x6 : Node := down x5 ⟨[false,false,false,true,false],10,12,4,[]⟩ 2 false
private def x7 : Node := down x6 ⟨[false,false,false,true,false,false],6,10,14,[]⟩ 2 false
private def x8 : Node := down x7 ⟨[false,false,false,true,false,false,true],12,16,4,[]⟩ 2 true
private def x9 : Node := down x8 ⟨[false,false,false,true,false,false,true,false],8,18,19,[]⟩ 2 false
private def x10 : Node := down x9 ⟨[false,false,false,true,false,false,true,false,false],4,10,21,[]⟩ 2 false
private def x11 : Node := down x10 ⟨[true,false,false,false],0,5,0,[true,false,false,false]⟩ 2 false
private def x12 : Node := down x10 ⟨[false,false,false,true,false,false,true,false,false,true],10,25,4,[]⟩ 2 true
private def x13 : Node := down x12 ⟨[false,false,false,true,false,false,true,false,false,true,false],6,29,30,[]⟩ 2 false
private def x14 : Node := down x13 ⟨[false,false,false,true,false,false,true,false,false,true,false,false],2,0,34,[false,false,false,true,false,false,true,false,false,true,false,false]⟩ 2 false
private def x15 : Node := down x13 ⟨[false,false,true,false,false,true,false,false,true,false,true],12,35,4,[]⟩ 2 true
private def x16 : Node := down x15 ⟨[false,false,true,false,false,true,false,false,true,false,true,false],8,39,40,[]⟩ 2 false
private def x17 : Node := down x16 ⟨[false,false,true,false,false,true,false,false,true,false,true,false,false],4,10,44,[]⟩ 2 false
private def x18 : Node := down x17 ⟨[true,false,false,false],0,5,0,[true,false,false,false]⟩ 2 false
private def x19 : Node := down x17 ⟨[false,false,true,false,false,true,false,false,true,false,true,false,false,true],10,50,4,[]⟩ 2 true
private def x20 : Node := down x19 ⟨[false,false,true,false,false,true,false,false,true,false,true,false,false,true,false],6,56,57,[]⟩ 2 false
private def x21 : Node := down x20 ⟨[false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false],2,0,63,[false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false]⟩ 2 false
private def x22 : Node := down x20 ⟨[false,true,false,false,true,false,false,true,false,true,false,false,true,false,true],12,64,4,[]⟩ 2 true
private def x23 : Node := down x22 ⟨[false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false],8,69,70,[]⟩ 2 false
private def x24 : Node := down x23 ⟨[false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false],4,10,76,[]⟩ 2 false
private def x25 : Node := down x23 ⟨[false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true],14,77,4,[]⟩ 2 true
private def x26 : Node := down x19 ⟨[true],16,6,4,[]⟩ 2 true
private def x27 : Node := down x16 ⟨[false,false,true,false,false,true,false,false,true,false,true,false,true],14,45,4,[]⟩ 2 true
private def x28 : Node := down x12 ⟨[true],16,6,4,[]⟩ 2 true
private def x29 : Node := down x9 ⟨[false,false,false,true,false,false,true,false,true],14,22,4,[]⟩ 2 true
private def x30 : Node := down x29 ⟨[false,false,false,true,false,false,true,false,true,false],10,26,4,[]⟩ 2 false
private def x31 : Node := down x30 ⟨[false,false,false,true,false,false,true,false,true,false,false],6,10,31,[]⟩ 2 false
private def x32 : Node := down x30 ⟨[true],16,6,4,[]⟩ 2 true
private def x33 : Node := down x6 ⟨[true],16,6,4,[]⟩ 2 true

private theorem c11 : Confirm 39 x11 := by
  unfold Confirm
  decide +kernel

private theorem c14 : Confirm 37 x14 := by
  unfold Confirm
  decide +kernel

private theorem c18 : Confirm 34 x18 := by
  unfold Confirm
  decide +kernel

private theorem c21 : Confirm 32 x21 := by
  unfold Confirm
  decide +kernel

private theorem c24 : Confirm 30 x24 := by
  unfold Confirm
  decide +kernel

private theorem c25 : Confirm 30 x25 := by
  unfold Confirm
  decide +kernel

private theorem c23 : Confirm 31 x23 :=
  both 30 x23 rfl
    (viaEdge 30 x23 2 false x24.x rfl c24)
    (viaEdge 30 x23 2 true x25.x rfl c25)

private theorem c22 : Confirm 32 x22 :=
  both 31 x22 rfl
    (viaEdge 31 x22 2 false x23.x rfl c23)
    (by unfold Edge;decide +kernel)

private theorem c20 : Confirm 33 x20 :=
  both 32 x20 rfl
    (viaEdge 32 x20 2 false x21.x rfl c21)
    (viaEdge 32 x20 2 true x22.x rfl c22)

private theorem c26 : Confirm 33 x26 := by
  unfold Confirm
  decide +kernel

private theorem c19 : Confirm 34 x19 :=
  both 33 x19 rfl
    (viaEdge 33 x19 2 false x20.x rfl c20)
    (viaEdge 33 x19 2 true x26.x rfl c26)

private theorem c17 : Confirm 35 x17 :=
  both 34 x17 rfl
    (viaEdge 34 x17 2 false x18.x rfl c18)
    (viaEdge 34 x17 2 true x19.x rfl c19)

private theorem c27 : Confirm 35 x27 := by
  unfold Confirm
  decide +kernel

private theorem c16 : Confirm 36 x16 :=
  both 35 x16 rfl
    (viaEdge 35 x16 2 false x17.x rfl c17)
    (viaEdge 35 x16 2 true x27.x rfl c27)

private theorem c15 : Confirm 37 x15 :=
  both 36 x15 rfl
    (viaEdge 36 x15 2 false x16.x rfl c16)
    (by unfold Edge;decide +kernel)

private theorem c13 : Confirm 38 x13 :=
  both 37 x13 rfl
    (viaEdge 37 x13 2 false x14.x rfl c14)
    (viaEdge 37 x13 2 true x15.x rfl c15)

private theorem c28 : Confirm 38 x28 := by
  unfold Confirm
  decide +kernel

private theorem c12 : Confirm 39 x12 :=
  both 38 x12 rfl
    (viaEdge 38 x12 2 false x13.x rfl c13)
    (viaEdge 38 x12 2 true x28.x rfl c28)

private theorem c10 : Confirm 40 x10 :=
  both 39 x10 rfl
    (viaEdge 39 x10 2 false x11.x rfl c11)
    (viaEdge 39 x10 2 true x12.x rfl c12)

private theorem c31 : Confirm 38 x31 := by
  unfold Confirm
  decide +kernel

private theorem c32 : Confirm 38 x32 := by
  unfold Confirm
  decide +kernel

private theorem c30 : Confirm 39 x30 :=
  both 38 x30 rfl
    (viaEdge 38 x30 2 false x31.x rfl c31)
    (viaEdge 38 x30 2 true x32.x rfl c32)

private theorem c29 : Confirm 40 x29 :=
  both 39 x29 rfl
    (viaEdge 39 x29 2 false x30.x rfl c30)
    (by unfold Edge;decide +kernel)

private theorem c9 : Confirm 41 x9 :=
  both 40 x9 rfl
    (viaEdge 40 x9 2 false x10.x rfl c10)
    (viaEdge 40 x9 2 true x29.x rfl c29)

private theorem c8 : Confirm 42 x8 :=
  both 41 x8 rfl
    (viaEdge 41 x8 2 false x9.x rfl c9)
    (by unfold Edge;decide +kernel)

private theorem c7 : Confirm 43 x7 :=
  both 42 x7 rfl
    (by unfold Edge;decide +kernel)
    (viaEdge 42 x7 2 true x8.x rfl c8)

private theorem c33 : Confirm 43 x33 := by
  unfold Confirm
  decide +kernel

private theorem c6 : Confirm 44 x6 :=
  both 43 x6 rfl
    (viaEdge 43 x6 2 false x7.x rfl c7)
    (viaEdge 43 x6 2 true x33.x rfl c33)

private theorem c5 : Confirm 45 x5 :=
  both 44 x5 rfl
    (viaEdge 44 x5 2 false x6.x rfl c6)
    (by unfold Edge;decide +kernel)

private theorem c4 : Confirm 46 x4 :=
  forced 45 x4 (by decide)
    (viaEdge 45 x4 2 true x5.x rfl c5)

private theorem c3 : Confirm 47 x3 :=
  both 46 x3 rfl
    (viaEdge 46 x3 3 false x4.x rfl c4)
    (by unfold Edge;decide +kernel)

private theorem c2 : Confirm 48 x2 :=
  both 47 x2 rfl
    (viaEdge 47 x2 3 false x3.x rfl c3)
    (by unfold Edge;decide +kernel)

private theorem c1 : Confirm 49 x1 :=
  both 48 x1 rfl
    (viaEdge 48 x1 3 false x2.x rfl c2)
    (by unfold Edge;decide +kernel)

private theorem c0 : Confirm 50 x0 :=
  both 49 x0 rfl
    (viaEdge 49 x0 3 false x1.x rfl c1)
    (by unfold Edge;decide +kernel)

theorem checked50 : reject 50 root 3 ((0,0),.north) []=true := c0

theorem cutoff50 {s : State} {N : Nat} (h : 7*N+23≤score s N)
    (hr : N≤reach s N+3) : N<50 := by
  have hx : Exact s 0 root :=
    ⟨List.mem_of_getElem? first_row,Tail.empty s,rfl⟩
  have hh : History s 0 [] := by intro z hz;cases hz
  apply Nat.lt_of_not_ge
  intro hn
  have hm := tight (m:=50) (u:=3) h hx hh (by omega)
    (by rw [show reach s 0=0 from rfl];omega)
  have he := checked50
  change reject 50 root 3 ((0,0),.north) []=false at hm
  rw [he] at hm
  contradiction

#print axioms checked50
#print axioms cutoff50
end LangtonsAnt.Oblique.Clock.Snow.Glaze.One
