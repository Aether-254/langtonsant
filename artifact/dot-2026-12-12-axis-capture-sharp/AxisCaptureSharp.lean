import AxisCapture
import PackedFinite

/-!
# The directed sparse-cut threshold is attained and sharp

A seven-cell board reaches the eighteen-column threshold with exactly
seven crossings. Another finite board reaches seventeen with exactly
seven, then leaves by a northwest standard highway. A third reaches
eighteen with eight entries and escapes southeast. Neither negative
example disproves eventual standardness.
-/

namespace LangtonsAnt.FreshPieces.Seven.Rendezvous
open EastExcursionReplay

def northeast : FiniteState :=
  ⟨[(-3,0),(-1,3),(-2,-1),(-2,4),(-3,1),(-1,-1),(-1,2)],(-1,2),.south⟩

def northwest : FiniteState :=
  ⟨[(-1,0),(-1,1),(-1,3),(-2,3),(-3,3),(-4,2),(-4,1),(-3,0),(-2,-1),(-1,4),
    (-2,5),(-3,6),(-3,7),(-2,7),(-1,6),(-1,9),(-1,8),(-2,6),(-4,4),(-4,3),
    (-5,2),(-5,0),(-5,-1),(-5,-3),(-5,-6),(-5,-7),(-6,0),(-6,-2),(-6,-4),(-6,-6),
    (-7,1),(-7,0),(-7,-1),(-7,-2),(-7,-4),(-7,-5),(-8,1),(-8,-1),(-8,-2),(-8,-4),
    (-9,0),(-9,-1),(-9,-2),(-9,-3),(-10,-1),(-10,-2)],(-1,0),.south⟩

def southeast : FiniteState :=
  ⟨[(-1,0),(-1,1),(-1,3),(-1,2),(-2,4),(-3,3),(-3,2),(-3,1),(-3,0),(-2,-1),
    (-2,5),(-3,5),(-4,4),(-4,3),(-4,2),(-4,1),(-4,0),(-4,-1),(-3,-2),(-2,-3),(-1,-4)],(-1,0),.south⟩

private def audit (fee : Nat) (p : Point) (d : Direction) : Nat → Nat → PackedState → Bool
  | 0, k, u => decide (k=fee ∧ u.pos=p ∧ u.dir=d)
  | n+1, k, u =>
    decide (InBox u.pos ∧ -5<u.pos.1) &&
      audit fee p d n (if u.pos.1<0 ∧ 0≤u.step.pos.1 then k+1 else k) u.step

private theorem audit_sound {n t k fee : Nat} {p : Point} {d : Direction}
    {s : State} {u : PackedState}
    (h : audit fee p d n k u = true)
    (hs : u.toState=run s t) (hc : (eastEntries 0 s t).length=k) :
    (eastEntries 0 s (t+n)).length=fee ∧ (run s (t+n)).pos=p ∧ (run s (t+n)).dir=d ∧
      ∀ j<n, -5<(run s (t+j)).pos.1 := by
  induction n generalizing t u k with
  | zero =>
    rw [audit,decide_eq_true_eq] at h
    rw [Nat.add_zero,hc,←hs]
    exact ⟨h.1,h.2.1,h.2.2,by simp⟩
  | succ n ih =>
    rw [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    have hs' : u.step.toState=run s (t+1) := by
      rw [PackedState.toState_step _ h.1.1,hs,run_succ]
    have hc' : (eastEntries 0 s (t+1)).length =
        if u.pos.1<0 ∧ 0≤u.step.pos.1 then k+1 else k := by
      simp only [eastEntries,List.range_succ,List.filter_append,List.length_append,List.filter_cons,List.filter_nil,←hs,←hs',PackedState.toState]
      rw [show ((List.range t).filter _).length=k from hc]
      by_cases hp : u.pos.1<0 ∧ 0≤u.step.pos.1 <;> simp [hp]
    obtain ⟨ha,hb,hd,he⟩ := ih h.2 hs' hc'
    rw [show t+n.succ=t+1+n by omega]
    refine ⟨ha,hb,hd,?_⟩
    intro j hj
    cases j with
    | zero => rw [Nat.add_zero,←hs]; exact h.1.2
    | succ j =>
      rw [show t+j.succ=t+1+j by omega]
      exact he j (by omega)

private theorem verified {n fee : Nat} {p : Point} {d : Direction} {s : FiniteState}
    (hb : ∀ q ∈ s.black, InBox q)
    (h : audit fee p d n 0 s.toPacked=true) :
    (eastEntries 0 s.toState n).length=fee ∧ (run s.toState n).pos=p ∧ (run s.toState n).dir=d ∧
      ∀ j<n, -5<(run s.toState j).pos.1 := by
  simpa only [Nat.zero_add] using audit_sound (s:=s.toState) (t:=0) h
    (s.toPacked_toState hb) (by simp [eastEntries])

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem ne_test : audit 7 (18,16) .east 809 0 northeast.toPacked=true := by decide +kernel
private theorem nw_test : audit 7 (17,9) .east 1015 0 northwest.toPacked=true := by decide +kernel
private theorem nw_final : audit 7 (-5,1) .west 1567 0 northwest.toPacked=true := by decide +kernel

theorem eighteen_attained :
    FiniteSupport northeast.toState.board ∧ northeast.pos.1<0 ∧
    (∀ p : Point, 0≤p.1 → northeast.toState.board p=false) ∧
    (run northeast.toState 809).pos.1=18 ∧ (eastEntries 0 northeast.toState 809).length=7 ∧
    ∃ T, StandardHighwayFrom northeast.toState T (2,2) := by
  obtain ⟨hc,hx,_,_⟩ := verified (by decide) ne_test
  have he : (run northeast.toState 809).pos.1=18 := congrArg Prod.fst hx
  have hw (p : Point) (hp : 0≤p.1) : northeast.toState.board p=false := by
    have hne : p ∉ northeast.black := fun h => by
      have hwest : ∀ q ∈ northeast.black, q.1<0 := by decide
      have := hwest _ h; omega
    exact decide_eq_false hne
  exact ⟨northeast.finiteSupport,by decide,hw,he,hc,
    sparse_cut (N:=809) (by decide) hw (by omega) (by omega)⟩

private theorem initial_mask :
    WidthTen.CellMask 5 2 (rotateState .south northwest.toState).board canon := by
  have hb : ∀ i : Fin 6, ∀ j : Fin 11,
      decide ((-5-(i.val:Int),3+(i.val:Int)-(j.val:Int)) ∈ northwest.black) =
        canon.testBit (11*i.val+j.val) := by decide +kernel
  intro p hx hlo hhi
  let i := (p.1-5).toNat
  let j := (weight p-2).toNat
  have hi : (i:Int)=p.1-5 := by dsimp [i]; omega
  have hj : (j:Int)=weight p-2 := by dsimp [j]; omega
  have hj' : j<11 := by omega
  change decide ((-p.1,-p.2) ∈ northwest.black)=canon.testBit (11*i+j)
  by_cases h : i<6
  · have he : (-p.1,-p.2)=(-5-(i:Int),3+(i:Int)-(j:Int)) := by
      unfold weight at hj
      apply Prod.ext <;> simp only <;> omega
    rw [he]
    exact hb ⟨i,h⟩ ⟨j,hj'⟩
  · have hne : (-p.1,-p.2) ∉ northwest.black := by
      have hlow : ∀ q ∈ northwest.black, -10≤q.1 := by decide
      intro hh
      have := hlow _ hh
      simp only at this
      omega
    rw [decide_eq_false hne]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show canon < 2^66 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem northwest_seed {u : State} (hp : u.pos=(-5,1)) (hd : u.dir=.west)
    (hm' : WidthTen.CellMask 5 2 (rotateState .south u).board canon) :
    ∃ T, StandardHighwayFrom u T (-2,2) := by
  let z := rotateState .south u
  have hx : z.pos=(5,-1) := by
    change rotatePoint .south u.pos=_
    rw [hp]; decide
  have hz : z.dir=.east := by
    change rotateDir .south u.dir=_
    rw [hd]; decide
  obtain ⟨T,hT⟩ := WidthTen.canonical_seed (s:=z) (B:=2)
    (congrArg Prod.fst hx) (by rw [hx]; decide) hz hm'
  have hback := hT.rotate (inverseRotation .south)
  unfold z at hback
  rw [rotateState_inverse] at hback
  exact ⟨T,by simpa only [inverseRotation,rotatePoint,Int.neg_neg] using hback⟩

private theorem nw_tail : ∃ T, StandardHighwayFrom northwest.toState T (-2,2) := by
  obtain ⟨_,hp,hd,he⟩ := verified (by decide) nw_final
  let s := northwest.toState
  have hm (n : Nat) (hn : n≤1567) :
      WidthTen.CellMask 5 2 (run (rotateState .south s) n).board canon := by
    induction n with
    | zero => exact initial_mask
    | succ n ih =>
      rw [run_succ]
      apply WidthTen.CellMask.west (ih (by omega))
      rw [rotate_run]
      change -(run northwest.toState n).pos.1 < 5
      have := he n (by omega)
      omega
  have hm' := hm 1567 (by decide)
  rw [rotate_run] at hm'
  obtain ⟨T,hT⟩ := northwest_seed hp hd hm'
  exact ⟨1567+T,hT.of_run⟩

theorem seventeen_not_northeast :
    FiniteSupport northwest.toState.board ∧ northwest.pos.1<0 ∧
    (∀ p : Point, 0≤p.1 → northwest.toState.board p=false) ∧
    (run northwest.toState 1015).pos.1=17 ∧ (eastEntries 0 northwest.toState 1015).length=7 ∧
    (∃ T, StandardHighwayFrom northwest.toState T (-2,2)) ∧
    ¬ ∃ T, StandardHighwayFrom northwest.toState T (2,2) := by
  obtain ⟨hc,hx,_,_⟩ := verified (by decide) nw_test
  refine ⟨northwest.finiteSupport,by decide,?_,congrArg Prod.fst hx,hc,nw_tail,?_⟩
  · intro p hp
    apply decide_eq_false
    intro hm
    have hwest : ∀ q ∈ northwest.black, q.1<0 := by decide
    have := hwest _ hm
    omega
  · rintro ⟨T,hT⟩
    obtain ⟨U,hU⟩ := nw_tail
    have h₁ := congrArg Prod.fst (hT.1 (T+U) (by omega)).1
    have h₂ := congrArg Prod.fst (hU.1 (T+U) (by omega)).1
    simp only at h₁ h₂
    omega

private theorem se_test : audit 8 (18,-14) .east 1001 0 southeast.toPacked=true := by
  decide +kernel

private def se_check (u : PackedState) : Bool :=
  decide (u.pos=(9,-13) ∧ u.dir=.east) &&
    (List.range 55).all fun i =>
      (List.range 11).all fun j =>
        u.toState.board (9+(i:Int),-15-(i:Int)+j) == canon.testBit (11*i+j)

private theorem se_seed :
    (match packedRun 851 southeast.toPacked with
    | none => false
    | some u => se_check u) = true := by decide +kernel

private theorem southeast_tail : ∃ T, StandardHighwayFrom southeast.toState T (2,-2) := by
  have h := se_seed
  cases hr : packedRun 851 southeast.toPacked with
  | none => simp [hr] at h
  | some u =>
    have ht : u.toState=run southeast.toState 851 := by
      rw [packedRun_sound hr,southeast.toPacked_toState (by decide)]
    simp only [hr,se_check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hd⟩,hmask⟩ := h
    have hm : WidthTen.CellMask 9 (-6) u.toState.board canon := by
      intro p hx hlo hhi
      let i := (p.1-9).toNat
      let j := (weight p-(-6)).toNat
      have hi : (i:Int)=p.1-9 := by dsimp [i]; omega
      have hj : (j:Int)=weight p-(-6) := by dsimp [j]; omega
      have hj' : j<11 := by omega
      change packedBoard u.bits p=canon.testBit (11*i+j)
      by_cases h : i<55
      · have h₁ := List.all_eq_true.mp hmask i (List.mem_range.mpr h)
        have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr hj')
        have he : p=(9+(i:Int),-15-(i:Int)+j) := by
          unfold weight at hj
          apply Prod.ext <;> simp only <;> omega
        rw [he]
        exact beq_iff_eq.mp h₂
      · have hn : ¬ InBox p := by unfold InBox; omega
        rw [packedBoard,ite_eq_right hn]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show canon<2^66 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    have hw : weight u.toState.pos=(-6)+2 := by change weight u.pos=_; rw [hp]; decide
    obtain ⟨T,hT⟩ := WidthTen.canonical_seed (s:=u.toState) (congrArg Prod.fst hp) hw hd hm
    rw [ht] at hT
    exact ⟨851+T,hT.of_run⟩

theorem eight_not_northeast :
    FiniteSupport southeast.toState.board ∧ southeast.pos.1<0 ∧
    (∀ p : Point, 0≤p.1 → southeast.toState.board p=false) ∧
    (run southeast.toState 1001).pos.1=18 ∧ (eastEntries 0 southeast.toState 1001).length=8 ∧
    (∃ T, StandardHighwayFrom southeast.toState T (2,-2)) ∧
    ¬ ∃ T, StandardHighwayFrom southeast.toState T (2,2) := by
  obtain ⟨hc,hx,_,_⟩ := verified (by decide) se_test
  refine ⟨southeast.finiteSupport,by decide,?_,congrArg Prod.fst hx,hc,southeast_tail,?_⟩
  · intro p hp
    apply decide_eq_false
    intro hm
    have hwest : ∀ q ∈ southeast.black, q.1<0 := by decide
    have := hwest _ hm
    omega
  · rintro ⟨T,hT⟩
    obtain ⟨U,hU⟩ := southeast_tail
    have h₁ := congrArg Prod.snd (hT.1 (T+U) (by omega)).1
    have h₂ := congrArg Prod.snd (hU.1 (T+U) (by omega)).1
    simp only at h₁ h₂
    omega

#print axioms eight_not_northeast
#print axioms eighteen_attained
#print axioms seventeen_not_northeast
end LangtonsAnt.FreshPieces.Seven.Rendezvous
