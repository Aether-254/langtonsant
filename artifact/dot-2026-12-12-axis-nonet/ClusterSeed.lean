import ClusterContacts
import OctetSeed

/-!
# Directed captures with up to three launches still passive

If the active cost is at least seven and the total budget is at most
ten, all possible unseen ink is in the first three columns. A north
seed at X+11 or farther and an east seed at X+8 or farther therefore
give genuine canonical masks in the actual state.
-/

namespace LangtonsAnt.FreshPieces.Cluster

def Arrived (s : State) (X : Int) (N : Nat) : Prop :=
  ∃ t≤N, (X+11≤(run s t).pos.1 ∧
       Octet.Seed (rotateState .east (run s t))) ∨
    (X+8≤(run s t).pos.1 ∧ Octet.Seed (run s t))

def Bank (s : State) (X Y : Int) (b : Nat) : Prop :=
  ∀ r : Point, X+2<r.1 → s.board r = Octet.tint b (rel X Y r)

variable {R : Plan} {s : State} {X Y parity : Int} {n b t N : Nat} {P : Ink}

theorem Linked.known (hr' : Valid R) (a : Linked R X Y parity n s b P) (hn : n≤3) : Bank s X Y b := by
  intro r hr
  have hnot : ¬ P r := by
    intro h
    have := a.stash.first_three hr' hn h
    omega
  apply Bool.eq_iff_iff.mpr
  rw [a.board r (by omega),Octet.tint]
  simp only [Octet.live,Octet.Frame,hnot,or_false]
  split <;> simp_all only [true_and,false_and,Bool.false_eq_true]

theorem north_sound (h : north b (rel X Y s.pos) s.dir=true) (hw : Bank s X Y b) :
    X+11≤s.pos.1 ∧ Octet.Seed (rotateState .east s) := by
  rw [north,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hx⟩,ht⟩ := h
  simp only [rel] at hx
  let B := s.pos.2-s.pos.1-2
  have hm : WidthTen.CellMask s.pos.2 B (rotateState .east s).board Octet.canon := by
    intro p hp hlo hhi
    let i := (p.1-s.pos.2).toNat
    let j := (weight p-B).toNat
    have hi' : (i:Int)=p.1-s.pos.2 := by dsimp [i]; omega
    have hj' : (j:Int)=weight p-B := by dsimp [j]; omega
    have hj : j<11 := by omega
    have hr : X+2<(-p.2,p.1).1 := by
      simp only
      unfold weight at hhi
      dsimp only [B] at hhi
      omega
    let q := rel X Y s.pos
    have he : rel X Y (-p.2,p.1)=(q.1+(i:Int)+2-j,q.2+(i:Int)) := by
      unfold weight at hj'
      dsimp only [B] at hj'
      apply Prod.ext <;> simp only [q,rel] <;> omega
    change s.board (-p.2,p.1) = Octet.canon.testBit (11*i+j)
    rw [hw _ hr,he]
    by_cases hi : i<32
    · have h₁ := List.all_eq_true.mp ht i (List.mem_range.mpr hi)
      have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr hj)
      simpa only [beq_iff_eq] using h₂
    · have hbound : 32≤q.1+(i:Int)+2-j := by simp only [q,rel]; omega
      rw [Octet.tint,ite_eq_right (by simp only; omega)]
      symm
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show Octet.canon<2^66 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨by omega,by simp [rotateState,rotateDir,hd,Direction.right],?_⟩
  simpa only [rotateState,rotatePoint,weight,B,Int.sub_eq_add_neg] using hm

theorem east_sound (h : east b (rel X Y s.pos) s.dir=true) (hw : Bank s X Y b) :
    X+8≤s.pos.1 ∧ Octet.Seed s := by
  rw [east,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hx⟩,ht⟩ := h
  simp only [rel] at hx
  refine ⟨by omega,hd,?_⟩
  intro p hp hlo hhi
  let i := (p.1-s.pos.1).toNat
  let j := (weight p-(weight s.pos-2)).toNat
  have hi' : (i:Int)=p.1-s.pos.1 := by dsimp [i]; omega
  have hj' : (j:Int)=weight p-(weight s.pos-2) := by dsimp [j]; omega
  have hj : j<11 := by omega
  let q := rel X Y s.pos
  have he : rel X Y p=(q.1+(i:Int),q.2-(i:Int)-2+j) := by
    unfold weight at hj'
    apply Prod.ext <;> simp only [q,rel] <;> omega
  change s.board p=Octet.canon.testBit (11*i+j)
  rw [hw _ (by omega),he]
  by_cases hi : i<32
  · have h₁ := List.all_eq_true.mp ht i (List.mem_range.mpr hi)
    have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr hj)
    simpa only [beq_iff_eq] using h₂
  · have hbound : 32≤q.1+(i:Int) := by simp only [q,rel]; omega
    rw [Octet.tint,ite_eq_right (by simp only; omega)]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show Octet.canon<2^66 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem ready_sound (hr : Valid R) (a : Linked R X Y parity n (run s t) b P) (hn : n≤3)
    (ht : t≤N) (h : ready b (rel X Y (run s t).pos) (run s t).dir=true) :
    Arrived s X N := by
  refine ⟨t,ht,?_⟩
  rw [ready,Bool.or_eq_true] at h
  exact h.imp (fun h => north_sound h (a.known hr hn)) (fun h => east_sound h (a.known hr hn))

theorem Arrived.standard (h : Arrived s X N) :
    (∃ T, StandardHighwayFrom s T (2,2)) ∨ (∃ T, StandardHighwayFrom s T (2,-2)) := by
  obtain ⟨t,_,h⟩ := h
  rcases h with h|h
  · obtain ⟨T,hT⟩ := h.2.rotated_tail
    exact .inl ⟨t+T,hT.of_run⟩
  · obtain ⟨T,hT⟩ := h.2.tail
    exact .inr ⟨t+T,hT.of_run⟩

#print axioms ready_sound
#print axioms Arrived.standard

end LangtonsAnt.FreshPieces.Cluster
