import SnowCheck

/-!
# Sharp-rate family, with a finite line of black pegs

For k≥0 start facing north with k marks at (−2j,0), 0≤j<k.
In the first 8k updates, exactly 6k different sites are queried,
of which exactly 5k were initially white. No infinite tail on this
family of finite boards is asserted.
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Ink Survey

def train (k : Nat) : FiniteState :=
  ⟨(List.range k).map (fun (j : Nat) => (-2*(j:Int),0)),(0,0),.north⟩

private def At (s : State) (n : Nat) (p : Point) (d : Direction) : Prop :=
  (run s n).pos=p ∧ (run s n).dir=d

private def Passed (x : Int) (p : Point) : Prop :=
  x<p.1 ∨ (x=p.1 ∧ p.2<0)

private def Front (s : State) (n : Nat) (x : Int) : Prop :=
  At s n (x,0) .north ∧ ∀ i, i<n → Passed x (run s i).pos

variable {s : State} {n j : Nat} {x : Int} {p q : Point} {d e : Direction} {c u : Bool}

private theorem progressOne (h : At s n p d) (hc : readColor s n=c)
    (ht : turn c d=e) (hm : move p e=q) : At s (n+1) q e := by
  change move (run s n).pos (turn (readColor s n) (run s n).dir)=q ∧
    turn (readColor s n) (run s n).dir=e
  rw [h.1,h.2,hc,ht,hm]
  exact ⟨rfl,rfl⟩

private theorem pending (h : Front s n x) (hq : At s (n+j) p d)
    (ha : ¬Passed x p) (he : ∀ i, i<j → (run s (n+i)).pos≠p) :
    Survey.fresh s (n+j)=true := by
  apply fresh_iff.mpr
  intro i hi eq
  rw [hq.1] at eq
  by_cases hl : i<n
  · exact ha (eq ▸ h.2 i hl)
  obtain ⟨r,rfl⟩ := Nat.le.dest (by omega : n≤i)
  exact he r (by omega) eq

private theorem pulse (hf : Survey.fresh s n=u) (h : readColor s n=c) :
    reach s (n+1)=reach s n+(if u then 1 else 0) ∧
    white s (n+1)=white s n+(if u && !c then 1 else 0) := by
  constructor
  · unfold reach
    rw [advance,hf,Bool.and_true]
  · rw [white_step,tick,hf,h]

set_option maxHeartbeats 1500000 in
private theorem car (h : Front s n x)
    (b0 : s.board (x,0)=true)
    (b1 : s.board (x-1,0)=false)
    (b2 : s.board (x-1,1)=false)
    (b3 : s.board (x,1)=false)
    (b6 : s.board (x-1,-1)=false)
    (b7 : s.board (x-2,-1)=false) :
    Front s (n+8) (x-2) ∧ reach s (n+8)=reach s n+6 ∧ white s (n+8)=white s n+5 := by
  have q0 : At s (n+0) (x,0) .north := h.1
  have f0 : Survey.fresh s (n+0)=true := by
    refine pending h q0 (by unfold Passed;omega) ?_
    intro _ ht;omega
  have r0 : readColor s (n+0)=true := by rw [(fresh_iff.mp f0).ink,q0.1,b0]
  have ht : Tail s n [] := ⟨n,rfl,fun _ hm => (Nat.not_lt_zero _ hm).elim⟩
  have h0 := ht.extend
  rw [show readColor s n=true from r0] at h0
  have q1 : At s (n+1) (x-1,0) .west :=
    progressOne q0 r0 rfl rfl
  have f1 : Survey.fresh s (n+1)=true := by
    refine pending h q1 (by unfold Passed;omega) ?_
    intro t ht
    have : t=0 := by omega
    subst t
    rw [q0.1]
    intro hp;have := Prod.mk.inj hp;omega
  have r1 : readColor s (n+1)=false := by rw [(fresh_iff.mp f1).ink,q1.1,b1]
  have h1 := h0.extend
  rw [r1] at h1
  have q2 : At s (n+2) (x-1,1) .north :=
    progressOne q1 r1 rfl rfl
  have f2 : Survey.fresh s (n+2)=true := by
    refine pending h q2 (by unfold Passed;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 := by omega
    rcases this with rfl|rfl
    · rw [q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
  have r2 : readColor s (n+2)=false := by rw [(fresh_iff.mp f2).ink,q2.1,b2]
  have h2 := h1.extend
  rw [r2] at h2
  have q3 : At s (n+3) (x,1) .east :=
    progressOne q2 r2 rfl (by apply Prod.ext <;> simp only [move] <;> omega)
  have f3 : Survey.fresh s (n+3)=true := by
    refine pending h q3 (by unfold Passed;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with rfl|rfl|rfl
    · rw [q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
  have r3 : readColor s (n+3)=false := by rw [(fresh_iff.mp f3).ink,q3.1,b3]
  have h3 := h2.extend
  rw [r3] at h3
  have q4 : At s (n+4) (x,0) .south :=
    progressOne q3 r3 rfl rfl
  obtain ⟨f4,r4⟩ := h3.forced (by decide)
  change readColor s (n+4)=false at r4
  have hx := h3.extend
  rw [r4] at hx
  have h4 : Tail s (n+5) [false,false,false,false] := hx.keep (by decide)
  have q5 : At s (n+5) (x-1,0) .west :=
    progressOne q4 r4 rfl rfl
  obtain ⟨f5,r5⟩ := h4.forced (by decide)
  change readColor s (n+5)=true at r5
  have q6 : At s (n+6) (x-1,-1) .south :=
    progressOne q5 r5 rfl rfl
  have f6 : Survey.fresh s (n+6)=true := by
    refine pending h q6 (by unfold Passed;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q3.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q4.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q5.1];intro hp;have := Prod.mk.inj hp;omega
  have r6 : readColor s (n+6)=false := by rw [(fresh_iff.mp f6).ink,q6.1,b6]
  have q7 : At s (n+7) (x-2,-1) .west :=
    progressOne q6 r6 rfl (by apply Prod.ext <;> simp only [move] <;> omega)
  have f7 : Survey.fresh s (n+7)=true := by
    refine pending h q7 (by unfold Passed;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q3.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q4.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q5.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q6.1];intro hp;have := Prod.mk.inj hp;omega
  have r7 : readColor s (n+7)=false := by rw [(fresh_iff.mp f7).ink,q7.1,b7]
  have q8 : At s (n+8) (x-2,0) .north :=
    progressOne q7 r7 rfl (by apply Prod.ext <;> simp only [move] <;> omega)
  have done : Front s (n+8) (x-2) := by
    refine ⟨q8,?_⟩
    intro i hi
    by_cases hl : i<n
    · have := h.2 _ hl
      unfold Passed at *
      omega
    obtain ⟨t,rfl⟩ := Nat.le.dest (by omega : n≤i)
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [q0.1];unfold Passed;omega
    · rw [q1.1];unfold Passed;omega
    · rw [q2.1];unfold Passed;omega
    · rw [q3.1];unfold Passed;omega
    · rw [q4.1];unfold Passed;omega
    · rw [q5.1];unfold Passed;omega
    · rw [q6.1];unfold Passed;omega
    · rw [q7.1];unfold Passed;omega
  have d0 : reach s (n+1)=reach s (n+0)+1 ∧ white s (n+1)=white s (n+0)+0 := pulse f0 r0
  have d1 : reach s (n+2)=reach s (n+1)+1 ∧ white s (n+2)=white s (n+1)+1 := pulse f1 r1
  have d2 : reach s (n+3)=reach s (n+2)+1 ∧ white s (n+3)=white s (n+2)+1 := pulse f2 r2
  have d3 : reach s (n+4)=reach s (n+3)+1 ∧ white s (n+4)=white s (n+3)+1 := pulse f3 r3
  have d4 : reach s (n+5)=reach s (n+4)+0 ∧ white s (n+5)=white s (n+4)+0 := pulse f4 r4
  have d5 : reach s (n+6)=reach s (n+5)+0 ∧ white s (n+6)=white s (n+5)+0 := pulse f5 r5
  have d6 : reach s (n+7)=reach s (n+6)+1 ∧ white s (n+7)=white s (n+6)+1 := pulse f6 r6
  have d7 : reach s (n+8)=reach s (n+7)+1 ∧ white s (n+8)=white s (n+7)+1 := pulse f7 r7
  refine ⟨done,?_,?_⟩
  · rewrite [d7.1,d6.1,d5.1,d4.1,d3.1,d2.1,d1.1,d0.1,Nat.add_zero n]
    omega
  · rewrite [d7.2,d6.2,d5.2,d4.2,d3.2,d2.2,d1.2,d0.2,Nat.add_zero n]
    omega

theorem train_size (k : Nat) : (train k).black.length=k := by
  simp [train]

theorem train_unique (k : Nat) : (train k).black.Nodup := by
  unfold train
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp
  intro i j hij he
  have := (Prod.mk.inj he).1
  omega

private theorem row (k : Nat) {p : Point} (hp : p.2≠0 ∨ p.1%2≠0) :
    (train k).toState.board p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have him : p∈(train k).black := of_decide_eq_true h
  obtain ⟨j,_,he⟩ := List.mem_map.mp him
  rw [←he] at hp
  omega

theorem train_counts (k : Nat) :
    reach (train k).toState (8*k)=6*k ∧ white (train k).toState (8*k)=5*k := by
  let s := (train k).toState
  have walk (i : Nat) (hi : i≤k) :
      Front s (8*i) (-2*(i:Int)) ∧ reach s (8*i)=6*i ∧ white s (8*i)=5*i := by
    induction i with
    | zero =>
      exact ⟨⟨⟨rfl,rfl⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl,rfl⟩
    | succ i ih =>
      obtain ⟨hf,hr,hw⟩ := ih (by omega)
      have hb : s.board (-2*(i:Int),0)=true := by
        have hm : (-2*(i:Int),0)∈(train k).black :=
          List.mem_map.mpr ⟨i,List.mem_range.mpr (show i<k by omega),rfl⟩
        exact decide_eq_true hm
      have he := car hf hb (row k (by omega)) (row k (by omega)) (row k (by omega))
        (row k (by omega)) (row k (by omega))
      rw [Nat.mul_succ,show -2*((↑(i+1)):Int) = -2*(i:Int)-2 by omega]
      refine ⟨he.1,?_,?_⟩
      · rw [he.2.1,hr,Nat.mul_succ]
      · rw [he.2.2,hw,Nat.mul_succ]
  exact (walk k (Nat.le_refl _)).2

theorem white_slope (a b : Nat) :
    (∃ C, ∀ f : FiniteState, ∀ n, a*white f.toState n≤b*n+C) → 5*a≤8*b := by
  rintro ⟨C,h⟩
  have hu := h (train (C+1)) (8*(C+1))
  rw [(train_counts _).2,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm a,Nat.mul_comm b] at hu
  apply Nat.le_of_not_lt
  intro hl
  have hw := Nat.mul_le_mul_right (C+1) (show 8*b+1≤5*a from hl)
  rw [Nat.add_mul,Nat.one_mul] at hw
  omega

#print axioms train_size
#print axioms train_unique
#print axioms train_counts
#print axioms white_slope
end LangtonsAnt.Oblique.Clock.Snow

/-!
# The two sharp intercepts for counting all fresh sites

The automaton losing one unit of credit after the first eight
blank steps sharpens the no-ink intercept from 17 to 16. To
handle arbitrary poses we use the fact that a local radius zero,
together with a first white reading, fixes the blank tape.
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Ink Review Survey Chord Chord.Tripod

variable {s t : State} {n : Nat}

private theorem suffix (s : State) (t C : Nat) (x : Row) (hx : x∈table)
    (hp : Tail s t x.past) (ht : 8*white s t+x.credit≤5*t+C) (hn : t≤n) :
    8*white s n≤5*n+C := by
  have hc := checked
  rw [check,Bool.and_eq_true,List.all_eq_true] at hc
  have walk (k : Nat) :
      ∃ y∈table, Tail s (t+k) y.past ∧ 8*white s (t+k)+y.credit≤5*(t+k)+C := by
    induction k with
    | zero => exact ⟨x,hx,hp,ht⟩
    | succ k ih =>
      obtain ⟨y,hy,ha,hb⟩ := ih
      obtain ⟨z,hz,he,hc'⟩ := transition ha (hc.2 y hy)
      rw [←Nat.add_assoc]
      exact ⟨z,hz,he,by rw [white_step];omega⟩
  obtain ⟨k,rfl⟩ := Nat.le.dest hn
  obtain ⟨_,_,_,hv⟩ := walk k
  omega

set_option maxHeartbeats 1200000 in
private theorem first_eight :
    white blank 8=7 ∧ ∀ i : Fin 8, 8*white blank i.val≤5*i.val+16 := by decide +kernel

theorem blank_bound (n : Nat) : 8*white blank n≤5*n+16 := by
  by_cases he : n<8
  · exact first_eight.2 ⟨n,he⟩
  let x : Row := ⟨[true,false,false,false],0,14,13,[true,false,false,false]⟩
  have hx : x∈table := List.mem_of_getElem? (i:=11) rfl
  have hp : Tail blank 8 x.past := by
    refine ⟨4,rfl,?_⟩
    intro i hi
    change i<4 at hi
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    unfold x
    rcases this with rfl|rfl|rfl|rfl <;> decide +kernel
  refine suffix blank 8 16 x hx hp ?_ (by omega)
  rw [first_eight.1]
  unfold x
  decide +kernel

theorem same_white (he : ∀ i, readColor s i=readColor t i) (n : Nat) :
    white s n=white t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hf : Survey.fresh s n=Survey.fresh t n := by
      apply Bool.eq_iff_iff.mpr
      rw [fresh_iff,fresh_iff]
      exact ⟨fun h => h.move he,fun h => h.move (fun i => (he i).symm)⟩
    rw [white_step,white_step,ih,tick,tick,he,hf]

theorem empty_bound (h : ∀ p, s.board p=false) (n : Nat) : 8*reach s n≤5*n+16 := by
  have hc : Covered blank 0 1 := by
    intro i hi
    refine ⟨0,by decide,?_⟩
    change blank.pos=_
    unfold Near mag at hi
    exact Prod.ext (by omega) (by omega)
  have hb : Local blank 0 := by intro p hp;contradiction
  have hs : Local s 0 := by intro p hp;rw [h] at hp;contradiction
  have he := hc.certain hb s hs (fun i hi => by
    have : i=0 := by omega
    subst i
    exact (h _).symm)
  have hw := blank_bound n
  rw [same_white he] at hw
  unfold white at hw
  simp only [h,Bool.not_false] at hw
  exact hw

#print axioms blank_bound
#print axioms same_white
#print axioms empty_bound
end LangtonsAnt.Oblique.Clock.Snow

/-!
# Complete accounting for finite lists

The coefficient of elapsed time here is fixed to 5/8. The white
discovery version has this exact best slope across **all finite
starts and horizons**. This does not assert that one fixed finite
start has a limiting discovery rate of 5/8.
-/
namespace LangtonsAnt.Oblique.Clock.Snow
open Survey

def Invoice (a b : Nat) (f : FiniteState) (n : Nat) : Prop :=
  8*reach f.toState n≤5*n+a*f.black.length+b

theorem bill {a b : Nat} (ha : 8≤a) (hb : 16≤b) (hc : 25≤a+b)
    (f : FiniteState) (n : Nat) : Invoice a b f n := by
  unfold Invoice
  by_cases h : f.black=[]
  · have hs : ∀ p, f.toState.board p=false := by intro p;simp [FiniteState.toState,h]
    have he := empty_bound hs n
    omega
  have hh : 0<f.black.length := List.length_pos_iff.mpr h
  have hs := every (s:=f.toState) (ps:=f.black) (fun _ hp => of_decide_eq_true hp) 0 n
  rw [Nat.zero_add,show reach f.toState 0=0 from rfl,Nat.sub_zero] at hs
  by_cases he : 17≤b
  · have := Nat.mul_le_mul_right f.black.length ha
    omega
  · have := Nat.mul_le_mul_right f.black.length (show 9≤a by omega)
    omega

set_option maxHeartbeats 1600000 in
theorem witnesses :
    reach finiteBlank.toState 8=7 ∧ reach notch.toState 11=10 := by decide +kernel

theorem necessary {a b : Nat}
    (h : ∀ f : FiniteState, f.black.Nodup → ∀ n, Invoice a b f n) :
    8≤a ∧ 16≤b ∧ 25≤a+b := by
  have h₀ := h finiteBlank (by decide) 8
  have h₁ := h notch (by decide) 11
  have h₂ := h (train (b+1)) (train_unique _) (8*(b+1))
  unfold Invoice at h₀ h₁ h₂
  rw [witnesses.1,show finiteBlank.black.length=0 from rfl,Nat.mul_zero] at h₀
  rw [witnesses.2,show notch.black.length=1 from rfl,Nat.mul_one] at h₁
  rw [(train_counts _).1,train_size] at h₂
  refine ⟨?_,by omega,by omega⟩
  apply Nat.le_of_not_lt
  intro ha
  have := Nat.mul_le_mul_right (b+1) (show a≤7 by omega)
  omega

theorem exact_set (a b : Nat) :
    (∀ f : FiniteState, f.black.Nodup → ∀ n, Invoice a b f n) ↔
      8≤a ∧ 16≤b ∧ 25≤a+b :=
  ⟨necessary,fun h f _ => bill h.1 h.2.1 h.2.2 f⟩

theorem exact_list (a b : Nat) :
    (∀ f : FiniteState, ∀ n, Invoice a b f n) ↔
      8≤a ∧ 16≤b ∧ 25≤a+b :=
  ⟨fun h => necessary (fun f _ => h f),fun h => bill h.1 h.2.1 h.2.2⟩

theorem optimal (a b : Nat) :
    (∃ C, ∀ f : FiniteState, ∀ n, a*white f.toState n≤b*n+C) ↔ 5*a≤8*b := by
  refine ⟨white_slope _ _,?_⟩
  intro h
  refine ⟨a*17,?_⟩
  intro f n
  have hm := Nat.mul_le_mul_left a (bound f.toState n)
  rw [Nat.mul_add,Nat.mul_left_comm a 8,Nat.mul_left_comm a 5] at hm
  have hn := Nat.mul_le_mul_right n h
  rw [Nat.mul_assoc,Nat.mul_assoc] at hn
  omega

#print axioms bill
#print axioms witnesses
#print axioms necessary
#print axioms exact_set
#print axioms exact_list
#print axioms optimal
end LangtonsAnt.Oblique.Clock.Snow
