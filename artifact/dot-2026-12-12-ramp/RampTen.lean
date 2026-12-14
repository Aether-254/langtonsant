import RampLoop

/-!
# An obligatory ten-letter read block at a shallow peak

The second white square forces two more black reads to the west.
Turning black again would return to the peak, contradicting its
single-use property. Two consecutive opposite-direction returns
then fix the two remaining input colours.
-/
namespace LangtonsAnt.Oblique.Ramp
open Meridian WidthTen DiagonalStrip

variable {i n a b W k N : Nat} {s : State} {B : Int} {p : Point}

private theorem previous {d : Direction} (hd : (run s (n+1)).dir=d)
    (hp : (run s (n+1)).pos=p) :
    (run s n).pos=move p d.right.right := by
  rw [arrive,hd] at hp
  rw [←hp]
  cases d <;> simp [move,Direction.right]

private theorem reverse_turn {c : Bool} {d : Direction}
    (hc : readColor s n=c) (hd : (run s (n+1)).dir=d) :
    (run s n).dir=if c then d.right else d.left := by
  rw [depart,hc] at hd
  cases c <;> cases d <;> cases he : (run s n).dir <;> rw [he] at hd <;>
    first | rfl | contradiction

private theorem back4 (h : (run s (n+4)).pos=p) (h0 : (run s n).pos=p)
    (h1 : (run s (n+1)).pos≠p) (h2 : (run s (n+2)).pos≠p)
    (h3 : (run s (n+3)).pos≠p) : readColor s (n+4)= !readColor s n := by
  unfold readColor
  rw [h,h0]
  change flip _ (run s (n+3)).pos p=_
  rw [flip_other _ (Ne.symm h3)]
  change flip _ (run s (n+2)).pos p=_
  rw [flip_other _ (Ne.symm h2)]
  change flip _ (run s (n+1)).pos p=_
  rw [flip_other _ (Ne.symm h1)]
  change flip _ (run s n).pos p=_
  rw [h0,flip_same]

private theorem back8 (h : (run s (n+8)).pos=p) (h0 : (run s n).pos=p)
    (h1 : (run s (n+1)).pos≠p) (h2 : (run s (n+2)).pos≠p)
    (h3 : (run s (n+3)).pos≠p) (h4 : (run s (n+4)).pos≠p)
    (h5 : (run s (n+5)).pos≠p) (h6 : (run s (n+6)).pos≠p)
    (h7 : (run s (n+7)).pos≠p) : readColor s (n+8)= !readColor s n := by
  unfold readColor
  rw [h,h0]
  change flip _ (run s (n+7)).pos p=_
  rw [flip_other _ (Ne.symm h7)]
  change flip _ (run s (n+6)).pos p=_
  rw [flip_other _ (Ne.symm h6)]
  change flip _ (run s (n+5)).pos p=_
  rw [flip_other _ (Ne.symm h5)]
  change flip _ (run s (n+4)).pos p=_
  rw [flip_other _ (Ne.symm h4)]
  change flip _ (run s (n+3)).pos p=_
  rw [flip_other _ (Ne.symm h3)]
  change flip _ (run s (n+2)).pos p=_
  rw [flip_other _ (Ne.symm h2)]
  change flip _ (run s (n+1)).pos p=_
  rw [flip_other _ (Ne.symm h1)]
  change flip _ (run s n).pos p=_
  rw [h0,flip_same]

structure Ten (s : State) (t : Nat) : Prop where
  delay : 4 ≤ t
  early : readColor s (t-4)=false
  input : readColor s (t-3)=true
  loops : Double s t .east
  output : readColor s (t+4)=true
  late : readColor s (t+5)=false

set_option maxHeartbeats 600000

theorem Ten.of_once (h : Double s (n+4) .east)
    (h8 : readColor s (n+8)=true)
    (hu : ∀ j, (run s j).pos=(run s (n+4)).pos → j=n+4) :
    Ten s (n+4) := by
  let p := (run s (n+4)).pos
  let c := move p .west
  let d := move p .south
  let a := move c .south
  let q := move a .west
  let r := move c .west
  have h4 : (run s (n+4)).pos=p := rfl
  have e4 : (run s (n+4)).dir=.east := h.first.enter
  have e3 : (run s (n+3)).dir=.north := h.first.approach
  have e2 : (run s (n+2)).dir=.east := reverse_turn (n:=n+2) h.start e3
  have e5 : (run s (n+5)).dir=.south := h.first.leave
  have e7 : (run s (n+7)).dir=.north := h.second.exit
  have h7 : readColor s (n+7)=true := h.finish
  have e8 : (run s (n+8)).dir=.west := by rw [depart s (n+7),h7,e7];rfl
  have e9 : (run s (n+9)).dir=.south := by rw [depart s (n+8),h8,e8];rfl
  have p3 : (run s (n+3)).pos=c := previous e4 h4
  have p2 : (run s (n+2)).pos=a := previous e3 p3
  have p1 : (run s (n+1)).pos=q := previous e2 p2
  have p5 : (run s (n+5)).pos=d := by rw [arrive s (n+4),e5,h4]
  have p6 : (run s (n+6)).pos=a := h.first.closed.trans p2
  have p7 : (run s (n+7)).pos=c := h.second.closed.trans p3
  have p8 : (run s (n+8)).pos=r := by rw [arrive s (n+7),e8,p7]
  have p9 : (run s (n+9)).pos=q := by rw [arrive s (n+8),e9,p8];rfl
  have sep (x y : Point) (h : x.1≠y.1 ∨ x.2≠y.2) : x≠y := by
    intro he;rw [he] at h;simp at h
  have h9 : readColor s (n+9)=false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have e10 : (run s (n+10)).dir=.east := by rw [depart s (n+9),hb,e9];rfl
    have p10 : (run s (n+10)).pos=a := by
      rw [arrive s (n+9),e10,p9]
      simp [q,move]
    have h10 : readColor s (n+10)=true := by
      have ht := back4 (n:=n+6) p10 p6 (by rw [p7];apply sep;simp only [a,move] <;> omega)
        (by rw [p8];apply sep;simp only [a,r,move] <;> omega) (by rw [p9];apply sep;simp only [q,move] <;> omega)
      have h6 : readColor s (n+6)=false := h.second.post
      rw [ht,h6];rfl
    have e11 : (run s (n+11)).dir=.north := by rw [depart s (n+10),h10,e10];rfl
    have p11 : (run s (n+11)).pos=c := by
      rw [arrive s (n+10),e11,p10]
      simp [a,move]
    have h11 : readColor s (n+11)=false := by
      have ht := back4 (n:=n+7) p11 p7 (by rw [p8];apply sep;simp only [r,move] <;> omega)
        (by rw [p9];apply sep;simp only [q,a,move] <;> omega) (by rw [p10];apply sep;simp only [a,move] <;> omega)
      rw [ht,h7];rfl
    have e12 : (run s (n+12)).dir=.east := by rw [depart s (n+11),h11,e11];rfl
    have p12 : (run s (n+12)).pos=p := by
      rw [arrive s (n+11),e12,p11]
      simp [c,move]
    have := hu _ p12
    omega
  have h1 : readColor s (n+1)=true := by
    have ht := back8 (n:=n+1) p9 p1 (by rw [p2];apply sep;simp only [q,move] <;> omega)
      (by rw [p3];apply sep;simp only [q,a,move] <;> omega) (by rw [h4];apply sep;simp only [q,a,c,move] <;> omega)
      (by rw [p5];apply sep;simp only [q,a,c,d,move] <;> omega) (by rw [p6];apply sep;simp only [q,move] <;> omega)
      (by rw [p7];apply sep;simp only [q,a,move] <;> omega) (by rw [p8];apply sep;simp only [q,a,r,move] <;> omega)
    rw [h9] at ht
    cases he : readColor s (n+1) <;> rw [he] at ht <;> first | contradiction | rfl
  have e1 : (run s (n+1)).dir=.south := reverse_turn h1 e2
  have p0 : (run s n).pos=r := by
    rw [previous e1 p1]
    simp [q,r,a,move,Direction.right]
  have h0 : readColor s n=false := by
    have ht := back8 p8 p0 (by rw [p1];apply sep;simp only [q,a,r,move] <;> omega)
      (by rw [p2];apply sep;simp only [a,r,move] <;> omega) (by rw [p3];apply sep;simp only [r,move] <;> omega)
      (by rw [h4];apply sep;simp only [r,c,move] <;> omega) (by rw [p5];apply sep;simp only [r,c,d,move] <;> omega)
      (by rw [p6];apply sep;simp only [a,r,move] <;> omega) (by rw [p7];apply sep;simp only [r,move] <;> omega)
    rw [h8] at ht
    cases he : readColor s n <;> rw [he] at ht <;> first | contradiction | rfl
  exact ⟨by omega,by rw [Nat.add_sub_cancel];exact h0,
    by rw [show n+4-3=n+1 by omega];exact h1,h,h8,h9⟩

#print axioms Ten.of_once
end LangtonsAnt.Oblique.Ramp

namespace LangtonsAnt.Oblique.Ramp
open Meridian WidthTen DiagonalStrip

variable {i a b W k N T : Nat} {s : State} {B : Int} {p : Point}

theorem Ten.shift (h : Ten (run s T) i) : Ten s (T+i) := by
  have := h.delay
  refine ⟨by omega,?_,?_,h.loops.shift,?_,?_⟩
  · rw [show T+i-4=T+(i-4) by omega,readColor,run_add]
    exact h.early
  · rw [show T+i-3=T+(i-3) by omega,readColor,run_add]
    exact h.input
  · rw [Nat.add_assoc,readColor,run_add]
    exact h.output
  · rw [Nat.add_assoc,readColor,run_add]
    exact h.late

theorem Ten.word (h : Ten s i) :
    [readColor s (i-4), readColor s (i-3), readColor s (i-2), readColor s (i-1),
      readColor s i, readColor s (i+1), readColor s (i+2), readColor s (i+3),
      readColor s (i+4), readColor s (i+5)] =
    [false,true,true,false,false,false,false,true,true,false] := by
  have h6 : readColor s (i+2)=false := h.loops.second.post
  rw [h.early,h.input,h.loops.start,h.loops.first.pre,h.loops.first.atSite,
    h.loops.first.post,h6,h.loops.finish,h.output,h.late]

theorem Edge.ten (h : Edge a b W k) (ht : Tube s 0 a b B W)
    (hp : linear a b p+k=B+W) (ha : (weight p+1)%2=axisParity s)
    (h₀ : s.pos.1<p.1-26) (hf : ∀ q : Point, p.1-25≤q.1 → s.board q=false)
    (hr : p.1≤(run s N).pos.1) :
    ∃ j i, j<i ∧ i≤N ∧ (run s j).pos=partner p ∧ (run s i).pos=p ∧
      Choice s j .west ∧ Ten s i ∧ (∀ t, t<i → (run s t).pos.1<p.1) ∧
      ∀ t, (run s t).pos=p → t=i := by
  obtain ⟨j,m,i,hjm,hmi,hi,hj,_,hp',_,hil,hlow,hd,hb⟩ := h.motifs ht hp ha h₀ hf hr
  have hi₀ : 4≤i := by have := crossing_displacement s i;rw [hp'] at this;omega
  have hc : Capped s a b (B+W) := fun u => (ht u (Nat.zero_le _)).2
  have hf' : Fresh s p := by
    refine ⟨?_,hf p (by omega)⟩
    intro he;rw [he] at h₀;omega
  have hu (t : Nat) (h' : (run s t).pos=p) : t=i := (h.rim hp).top.once hc hf' h' hp'
  refine ⟨j,i,by omega,hi,hj,hp',hlow,?_,hil,hu⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hi₀
  rw [Nat.add_comm] at hn
  subst i
  exact Ten.of_once hd hb (fun t he => hu t (he.trans hp'))

#print axioms Ten.word
#print axioms Edge.ten
end LangtonsAnt.Oblique.Ramp
