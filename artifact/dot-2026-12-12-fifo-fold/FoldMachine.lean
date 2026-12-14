import FoldCall

/-!
# Executable folded test

Only the heights of new arrivals from the west are supplied. Interior
steps are deterministic. At a right exit the oldest completed launch
provides both the required height and the landing height. With no
completed launch left, the exit must close the current launch at the
last pair, with no unused input.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def walker (v : Point) : Nat → State → Int → List Ticket → List Int → Bool
  | 0,_,_,_,_ => false
  | n+1,c,o,q,l =>
    let z := step (step c)
    if z.pos.1 < 0 then
      match l with
      | [] => false
      | y::ys => walker v n ⟨z.board,(0,y),.east⟩ y (q++[(o,z.pos.2)]) ys
    else if z.pos.1 < v.1 then walker v n z o q l
    else match q with
    | [] => decide (z.pos.2=o+v.2 ∧ n=0 ∧ l=[])
    | (u,r)::qs => decide (z.pos.2=u+v.2) &&
        walker v n ⟨z.board,(v.1-1,r+v.2),.west⟩ o qs l

def test (v : Point) (P : Nat) (ys : List Int) : Bool :=
  decide (0<v.1 ∧ P%2=0) &&
    walker v (P/2) ⟨fun _ => false,(0,0),.east⟩ 0 [] ys

def agrees (R : Int) (b : Board) (u : State) : Prop :=
  ∀ p : Point, 0≤p.1 ∧ p.1<R → b p=u.board p

def frame (u : State) (b : Board) : State := ⟨b,u.pos,u.dir⟩

variable {s : State} {t n i : Nat} {R : Int} {b : Board}

theorem agrees.step (hb : agrees R b s) (hx : 0≤s.pos.1 ∧ s.pos.1<R) :
    LangtonsAnt.step (frame s b) = frame (LangtonsAnt.step s) (LangtonsAnt.flip b s.pos) ∧
    agrees R (LangtonsAnt.flip b s.pos) (LangtonsAnt.step s) := by
  constructor
  · simp only [frame,LangtonsAnt.step,hb s.pos hx]
  · intro p hp
    change LangtonsAnt.flip b s.pos p=LangtonsAnt.flip s.board s.pos p
    simp only [LangtonsAnt.flip,hb p hp]

theorem agrees.pair (hb : agrees R b (run s t))
    (ht : 0≤(run s t).pos.1 ∧ (run s t).pos.1<R)
    (hd : (run s t).dir.horizontal=true) :
    ∃ b', LangtonsAnt.step (LangtonsAnt.step (frame (run s t) b))=frame (run s (t+2)) b' ∧ agrees R b' (run s (t+2)) := by
  obtain ⟨he,hb'⟩ := hb.step ht
  have ht' : 0≤(run s (t+1)).pos.1 ∧ (run s (t+1)).pos.1<R := by
    rw [same_column hd]
    exact ht
  obtain ⟨he',hb''⟩ := hb'.step ht'
  exact ⟨_,by rw [he,he'];rfl,hb''⟩

theorem agrees.gap (hb : agrees R b (run s t)) (hg : Gap s R t n) :
    agrees R b (run s n) := fun p hp => (hb p hp).trans (hg.board hp).symm

theorem inside_tick (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<R) :
    (tape s 0 R (t+1)).length=(tape s 0 R t).length+1 := by
  simp only [tape,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil,
    inBlock,decide_eq_true hx,ite_true,List.length_append,List.length_singleton]

theorem tape_monotone (s : State) (R : Int) (hi : i≤n) :
    (tape s 0 R i).length≤(tape s 0 R n).length := by
  have he : List.range n = List.range i ++ (List.range (n-i)).map (i+·) := by
    rw [←List.range_add,show i+(n-i)=n by omega]
  rw [tape,tape,he,List.filter_append,List.length_append]
  omega

theorem tick_both (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<R)
    (hd : (run s t).dir.horizontal=true) :
    (tape s 0 R (t+2)).length=(tape s 0 R t).length+2 := by
  have hx' : 0≤(run s (t+1)).pos.1 ∧ (run s (t+1)).pos.1<R := by
    rw [same_column hd]; exact hx
  rw [inside_tick hx',inside_tick hx]

#print axioms agrees.pair
#print axioms tick_both

end LangtonsAnt.FreshPieces.Fold
