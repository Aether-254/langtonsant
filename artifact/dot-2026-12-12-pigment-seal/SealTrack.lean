import SealTable

/-!
# Every phase-two standard read tail fits the live stencil

No initial support hypothesis is needed here. First reads settle the
initial bit at a site. A site missed by the whole block is unchanged
and can instead be checked two columns closer to the next origin.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
variable {s : State} {X Y : Int} {n i j : Nat}

structure Track (s : State) : Prop where
  heading : s.dir=.east
  reads : ∀ i, readColor s i=hue i

theorem Track.follows (h : Track s) (k : Nat) :
    (run s k).pos=addPoint s.pos (puppet k).1 ∧ (run s k).dir=(puppet k).2 := by
  induction k with
  | zero => exact ⟨(addPoint_zero _).symm,h.heading⟩
  | succ k ih =>
    have c : (run s k).board (run s k).pos=hue k := h.reads k
    rw [ih.1] at c
    simp only [run_succ,step,puppet,c,ih.1,ih.2,move_addPoint,and_self]

theorem Track.next (h : Track s) :
    Track (run s 104) ∧ (run s 104).pos=addPoint s.pos (2,-2) := by
  have k := h.follows 104
  rw [puppet_table.1] at k
  refine ⟨⟨k.2,?_⟩,k.1⟩
  intro i
  rw [show readColor (run s 104) i=readColor s (104+i) by
    unfold readColor;rw [run_add],h.reads]
  unfold hue certifiedColor
  rw [show (104+i+2)%104=(i+2)%104 by omega]

theorem Track.seen (h : Track s) (p : Point) (k : Nat) :
    match first p k with
    | some c => s.board (addPoint s.pos p)=c
    | none => (run s k).board (addPoint s.pos p)=s.board (addPoint s.pos p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [first]
    cases e : first p k with
    | some c =>
      rw [e] at ih
      exact ih
    | none =>
      rw [e] at ih
      change (run s k).board (addPoint s.pos p)=s.board (addPoint s.pos p) at ih
      have g := (h.follows k).1
      by_cases eq : (puppet k).1=p
      · simp only [eq,↓reduceIte]
        rw [eq] at g
        rw [←ih,←g]
        exact h.reads k
      have ne : addPoint s.pos p≠(run s k).pos := by
        rw [g]
        intro z
        have a := congrArg Prod.fst z
        have b := congrArg Prod.snd z
        simp only [addPoint] at a b
        exact eq (by apply Prod.ext <;> omega)
      simp only [eq,↓reduceIte,run_succ,step,flip_other _ ne,ih]

theorem far_column (hi : 6≤i) : seedColumn i=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, i=k+6 := ⟨i-6,by omega⟩
  rfl

theorem first_far (hi : 8≤i) (hj : j≤10) : rowOK i j=true := by
  have none (k : Nat) (hk : k≤104) : first (offset i j) k=none := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have lt := puppet_table.2.1 ⟨k,by omega⟩
      have miss : (puppet k).1≠offset i j := by
        intro eq
        change (puppet k).1.1<8 at lt
        rw [eq] at lt
        simp only [offset] at lt
        omega
      simp only [first,ih (by omega),miss,↓reduceIte]
  have lim : seedStart j≤6 := puppet_table.2.2 ⟨j,by omega⟩
  delta rowOK
  rw [none 104 (by omega)]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),by
    rw [far_column (i:=i-2) (by omega),far_column (i:=i) (by omega)]
    simp⟩

theorem Track.matches (h : Track s) :
    SeedMatch s.pos.1 (weight s.pos-2) s.board := by
  intro i j hj hji
  have target (u : State) (i : Nat) :
      seedPoint u.pos.1 (weight u.pos-2) i j=addPoint u.pos (offset i j) := by
    apply Prod.ext <;> simp only [seedPoint,weight,addPoint,offset] <;> omega
  rw [target]
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    have ok : rowOK i j=true := by
      by_cases e : i<8
      · exact row_table ⟨i,e⟩ ⟨j,by omega⟩ hji
      exact first_far (by omega) hj
    have got := h.seen (offset i j) 104
    delta rowOK at ok
    cases e : first (offset i j) 104 with
    | some c =>
      rw [e] at ok got
      exact Eq.trans got (eq_of_beq ok)
    | none =>
      rw [e] at ok got
      obtain ⟨le,eq⟩ := Bool.and_eq_true_iff.mp ok
      have lo : seedStart j+2≤i := of_decide_eq_true le
      have next := ih (i-2) (by omega) h.next.1 (by omega)
      have ex : addPoint (run s 104).pos (offset (i-2) j)=addPoint s.pos (offset i j) := by
        rw [h.next.2]
        apply Prod.ext <;> simp only [addPoint,offset] <;> omega
      rw [ex] at next
      exact Eq.trans (Eq.symm got) (Eq.trans next (eq_of_beq eq))

#print axioms Track.follows
#print axioms Track.next
#print axioms Track.seen
#print axioms Track.matches
end LangtonsAnt.Pigment.Seal
