import AtollPort

/-! # Transport at adjacent residues of the two odd levels -/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem shifted (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ht : t%2=1) (s : Bool) (l : Int) (hl : l%(wordDrift P r).1=l) :
    slot P r (edge t s) (!s) false (jump P r s l) = slot P r t s true l := by
  rw [outgoing h hz ht]
  apply List.countP_congr
  intro i _
  simp only [beq_iff_eq,jump,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show Light.lane P r i+delta s-(l+delta s)=Light.lane P r i-l by omega,
    ←Int.emod_eq_emod_iff_emod_sub_eq_zero,hl]
  simp [Light.lane]

theorem next (k b : Int) (i : Nat) : index k (b+1) i=index k b (i+1) := by
  unfold index
  rw [show b+1+(i:Int)=b+((i+1:Nat):Int) by omega]

theorem ahead (P : Nat) (r : Nat → Bool) (b : Int) (i : Nat) :
    jump P r true (index (wordDrift P r).1 b i)=index (wordDrift P r).1 b (i+1) := by
  simp [jump,delta,index,Int.add_assoc]

theorem behind (P : Nat) (r : Nat → Bool) (b : Int) (i : Nat) :
    jump P r false (index (wordDrift P r).1 b (i+1))=index (wordDrift P r).1 b i := by
  simp [jump,delta,index,Int.add_assoc]

theorem check_alignment (q : Roster P r t) (b : Int) (i : Nat) :
    Flags.line q.align (mark (pos q false) (index (wordDrift P r).1 b i))
      (mark (pos q true) (index (wordDrift P r).1 b (i+1)))=true := by
  let l := index (wordDrift P r).1 b i
  have hl : l%(wordDrift P r).1=l := Int.emod_emod _ _
  have he : jump P r true (pos q false)=jump P r true l ↔ pos q false=l := by
    unfold jump
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [show pos q false+delta true-(l+delta true)=pos q false-l by omega,
      ←Int.emod_eq_emod_iff_emod_sub_eq_zero,hl,show pos q false%(wordDrift P r).1=pos q false
        from Int.emod_emod _ _]
  rw [←ahead P r]
  change Flags.line q.align (mark (pos q false) l)
    (mark (pos q true) (jump P r true l))=true
  cases e : q.align
  · have hn : pos q true ≠ jump P r true (pos q false) := of_decide_eq_false e
    by_cases hx : pos q false=l
    · rw [hx] at hn
      simp [Flags.line,mark,hn]
    · simp [Flags.line,mark,hx]
  · have ht : pos q true = jump P r true (pos q false) := of_decide_eq_true e
    simp [Flags.line,mark,ht,he]

def mode (L : Roster P r t) (H : Roster P r (t+2)) : Flags :=
  ⟨beta r L.wu,beta r L.wd,!(beta r H.wu),!(beta r H.wd),L.align,H.align⟩

def column (L : Roster P r t) (H : Roster P r (t+2)) (b : Int) (i : Nat) : Letter :=
  let l := index (wordDrift P r).1 b i
  let u := index (wordDrift P r).1 (b+1) i
  ⟨mark (pos L true) l,mark (pos L false) l,amount (spares L true) l,
   mark (pos H true) u,mark (pos H false) u,amount (spares H false) u⟩

theorem adjacent (L : Roster P r t) (H : Roster P r (t+2))
    (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (b : Int) (i : Nat) :
    (mode L H).step (column L H b i) (column L H b (i+1))=true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨check_alignment L b i,check_alignment H (b+1) i⟩,?_⟩
  let k := (wordDrift P r).1
  have ht := L.odd
  have hw : RankPorts.parity (t+1)=true := by simp [RankPorts.parity];omega
  have a := incoming h hz ht true (index k b (i+1))
  have c := incoming h hz H.odd false (index k (b+1) i)
  have d := shifted h hz ht true (index k b i) (Int.emod_emod _ _)
  have e := shifted h hz H.odd false (index k (b+1) (i+1)) (Int.emod_emod _ _)
  have hu : edge (t+2) false=t+1 := by simp [edge];omega
  have hy : edge t true=t+1 := rfl
  rw [show jump P r true (index k b i)=index k b (i+1) from ahead P r b i] at d
  rw [show jump P r false (index k (b+1) (i+1))=index k (b+1) i from behind P r (b+1) i] at e
  rw [hy,Bool.not_true,slot_cost L] at a d
  rw [hu,next k b i,slot_cost H] at c
  rw [hu,next k b i,slot_cost H] at e
  have co := Pelagic.compatible h hz h.2.1 (t+1) false (index k b (i+1))
  rw [hw,a,d,c,e] at co
  simp only [Flags.left,Flags.right,mode,column,whites,←next (wordDrift P r).1 b i,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,beq_true,beq_false,k] at co ⊢
  exact co

end LangtonsAnt.OddTransit.Atoll
