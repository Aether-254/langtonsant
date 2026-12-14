import TenCheck

/-!
# Meaning of projected columns and paired moves

All coordinates are relative to the same physical rectangle. Dropping
columns can only relax future west motion; every retained color still
has to agree with the actual board.
-/

namespace LangtonsAnt.AxialTen
open AxialNine (horizontal vertical)

def Column (X B : Int) (L c : Nat) (board : Board) : Prop :=
  ∀ y : Nat, y<10 → board (X+L,B+y) = c.testBit y

def Table.Right (T : Table) (X B : Int) (L b : Nat) (board : Board) : Prop :=
  ∀ x y : Nat, 0<x → L+x<T.width → y<10 →
    board (X+L+x,B+y) = b.testBit (10*(x-1)+y)

def Table.Band (T : Table) (X B : Int) (s : State) : Prop :=
  X≤s.pos.1 → s.pos.1<X+T.width → B≤s.pos.2 ∧ s.pos.2<B+10

variable {T : Table} {X B : Int} {L D c b x y : Nat} {p : Point} {board : Board}

theorem Column.away (ha : Column X B L c board) (hp : p.1 ≠ X+L) :
    Column X B L c (flip board p) := by
  intro j hj
  rw [flip_other _ (by intro h; apply hp; rw [← h]), ha j hj]

theorem Column.toggle (ha : Column X B L c board) (hp : p=(X+L,B+y)) :
    Column X B L (c ^^^ 2^y) (flip board p) := by
  subst p
  intro j hj
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← ha j hj]
  by_cases he : y=j
  · subst j
    simp
  · rw [flip_other _ (by intro e; apply he; have := congrArg Prod.snd e; simp at this; omega)]
    simp [he]

theorem Table.Right.left (ha : T.Right X B L b board) (hp : p.1 ≤ X+L) :
    T.Right X B L b (flip board p) := by
  intro i j hi ht hj
  have hn : (X+L+i,B+j) ≠ p := by
    intro h
    rw [←h] at hp
    dsimp only at hp
    omega
  rw [flip_other _ hn,ha i j hi ht hj]

theorem Table.Right.toggle (ha : T.Right X B L b board)
    (hp : p=(X+L+x,B+y)) (hx : 0<x) (hy : y<10) :
    T.Right X B L (b ^^^ 2^(10*(x-1)+y)) (flip board p) := by
  subst p
  intro i j hi ht hj
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← ha i j hi ht hj]
  by_cases he : 10*(x-1)+y = 10*(i-1)+j
  · have ex : x=i := by omega
    have ey : y=j := by omega
    subst x y
    simp
  · have hn : (X+L+i,B+j) ≠ (X+L+x,B+y) := by
      intro e
      simp only [Prod.mk.injEq] at e
      omega
    rw [flip_other _ hn]
    simp [he]

theorem Table.Right.project (ha : T.Right X B L b board) (hd : L<D)
    (ht : D<T.width) :
    Column X B D ((b >>> (10*(D-L-1)))%1024) board ∧
    T.Right X B D ((b >>> (10*(D-L-1))) >>> 10) board := by
  constructor
  · intro j hj
    have h := ha (D-L) j (by omega) (by omega) hj
    rw [show X+L+((D-L:Nat):Int) = X+D by omega] at h
    rw [show (1024:Nat)=2^10 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simpa [hj] using h
  · intro i j hi hu hj
    have h := ha (D-L+i) j (by omega) (by omega) hj
    rw [show X+L+((D-L+i:Nat):Int) = X+D+i by omega] at h
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    rw [show 10*(D-L-1)+(10+(10*(i-1)+j))=10*(D-L+i-1)+j by omega]
    exact h

variable {s : State} {e u : Bool}

theorem first (hd : s.dir=horizontal e) (hu : (s.board s.pos == e)=u) :
    (step s).pos.1=s.pos.1 ∧
    (step s).pos.2=s.pos.2+(if u then 1 else -1) ∧
    (step s).dir=vertical u := by
  subst u
  cases e <;> cases h : s.board s.pos <;>
    simp [step,hd,h,horizontal,vertical,turn,Direction.left,Direction.right,move] <;> omega

theorem second (hd : s.dir=vertical u) (he : (s.board s.pos != u)=e) :
    (step s).pos.1=s.pos.1+(if e then 1 else -1) ∧
    (step s).pos.2=s.pos.2 ∧
    (step s).dir=horizontal e := by
  subst e
  cases u <;> cases h : s.board s.pos <;>
    simp [step,hd,h,horizontal,vertical,turn,Direction.left,Direction.right,move] <;> omega

theorem from_west (hx : s.pos.1<X+L) :
    (step s).pos.1<X+L ∨ ((step s).pos.1=X+L ∧ (step s).dir=horizontal true) := by
  simp only [step, AxialNine.move_x]
  cases turn (s.board s.pos) s.dir <;> simp [AxialNine.dx,horizontal] <;> omega

theorem aligned (hp : (X+B+1)%2=axisParity s) (hd : s.dir=horizontal e)
    (hx : s.pos.1=X+L) (hy : s.pos.2=B+y) : y%2=L%2 := by
  cases e <;> simp [axisParity,hd,horizontal,weight,hx,hy,Direction.horizontal] at hp <;> omega

end LangtonsAnt.AxialTen
