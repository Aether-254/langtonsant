import SnowCheck

/-!
# Paired extremizers with an arbitrary number of initial marks

The same eight-step primitive handles both starting phases.
It begins and ends facing south, displaces the head by (−2,0),
queries six new sites in [n,n+8), and needs only one new mark.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Rail
open Ink Survey

def At (s : State) (n : Nat) (p : Point) (d : Direction) : Prop :=
  (run s n).pos=p ∧ (run s n).dir=d

def Cleared (x : Int) (p : Point) : Prop :=
  x-1<p.1 ∨ (x-1=p.1 ∧ 0≤p.2)

structure Ready (s : State) (n : Nat) (x : Int) : Prop where
  pose : At s n (x,0) .south
  band : ∀ i, i<n → Cleared x (run s i).pos
  cue : Tail s n [true,false,false,false]

variable {s : State} {n j : Nat} {x : Int} {p q : Point} {d e : Direction} {c b : Bool}

private theorem stepAt (h : At s n p d) (hc : readColor s n=c)
    (ht : turn c d=e) (hm : move p e=q) : At s (n+1) q e := by
  change move (run s n).pos (turn (readColor s n) (run s n).dir)=q ∧
    turn (readColor s n) (run s n).dir=e
  rw [h.1,h.2,hc,ht,hm]
  exact ⟨rfl,rfl⟩

private theorem new_site (h : Ready s n x) (hq : At s (n+j) p d)
    (ha : ¬Cleared x p) (he : ∀ i, i<j → (run s (n+i)).pos≠p) :
    Survey.fresh s (n+j)=true := by
  apply fresh_iff.mpr
  intro i hi eq
  rw [hq.1] at eq
  by_cases hl : i<n
  · exact ha (eq ▸ h.band i hl)
  obtain ⟨r,rfl⟩ := Nat.le.dest (by omega : n≤i)
  exact he r (by omega) eq

private theorem pay (h : Survey.fresh s n=b) :
    reach s (n+1)=reach s n+(if b then 1 else 0) := by
  unfold reach
  rw [advance,h,Bool.and_true]

set_option maxHeartbeats 1800000 in
theorem eight (h : Ready s n x)
    (b2 : s.board (x-1,-1)=false)
    (b3 : s.board (x-2,-1)=false)
    (b4 : s.board (x-2,0)=true)
    (b5 : s.board (x-3,0)=false)
    (b6 : s.board (x-3,1)=false)
    (b7 : s.board (x-2,1)=false) :
    Ready s (n+8) (x-2) ∧ reach s (n+8)=reach s n+6 := by
  have q0 : At s n (x,0) .south := h.pose
  obtain ⟨f0,r0⟩ := h.cue.forced (by decide)
  change readColor s n=false at r0
  have q1 : At s (n+1) (x-1,0) .west := stepAt q0 r0 rfl rfl
  have hx := h.cue.extend
  rw [r0] at hx
  have h1 : Tail s (n+1) [false,false,false,false] := hx.keep (by decide)
  obtain ⟨f1,r1⟩ := h1.forced (by decide)
  change readColor s (n+1)=true at r1
  have q2 : At s (n+2) (x-1,-1) .south :=
    stepAt q1 r1 rfl rfl
  have f2 : Survey.fresh s (n+2)=true := by
    refine new_site h q2 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 := by omega
    rcases this with rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
  have r2 : readColor s (n+2)=false := by rw [(fresh_iff.mp f2).ink,q2.1,b2]
  have q3 : At s (n+3) (x-2,-1) .west :=
    stepAt q2 r2 rfl (by apply Prod.ext <;> simp only [move] <;> omega)
  have f3 : Survey.fresh s (n+3)=true := by
    refine new_site h q3 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
  have r3 : readColor s (n+3)=false := by rw [(fresh_iff.mp f3).ink,q3.1,b3]
  have q4 : At s (n+4) (x-2,0) .north :=
    stepAt q3 r3 rfl rfl
  have f4 : Survey.fresh s (n+4)=true := by
    refine new_site h q4 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q3.1];intro hp;have := Prod.mk.inj hp;omega
  have r4 : readColor s (n+4)=true := by rw [(fresh_iff.mp f4).ink,q4.1,b4]
  have q5 : At s (n+5) (x-3,0) .west :=
    stepAt q4 r4 rfl (by apply Prod.ext <;> simp only [move] <;> omega)
  have f5 : Survey.fresh s (n+5)=true := by
    refine new_site h q5 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q3.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q4.1];intro hp;have := Prod.mk.inj hp;omega
  have r5 : readColor s (n+5)=false := by rw [(fresh_iff.mp f5).ink,q5.1,b5]
  have q6 : At s (n+6) (x-3,1) .north :=
    stepAt q5 r5 rfl rfl
  have f6 : Survey.fresh s (n+6)=true := by
    refine new_site h q6 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q3.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q4.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q5.1];intro hp;have := Prod.mk.inj hp;omega
  have r6 : readColor s (n+6)=false := by rw [(fresh_iff.mp f6).ink,q6.1,b6]
  have q7 : At s (n+7) (x-2,1) .east :=
    stepAt q6 r6 rfl (by apply Prod.ext <;> simp only [move] <;> omega)
  have f7 : Survey.fresh s (n+7)=true := by
    refine new_site h q7 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q3.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q4.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q5.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q6.1];intro hp;have := Prod.mk.inj hp;omega
  have r7 : readColor s (n+7)=false := by rw [(fresh_iff.mp f7).ink,q7.1,b7]
  have q8 : At s (n+8) (x-2,0) .south := stepAt q7 r7 rfl rfl
  have h4 : Tail s (n+4) [] := ⟨n+4,rfl,fun _ hm => (Nat.not_lt_zero _ hm).elim⟩
  have h5 := h4.extend
  rw [r4] at h5
  have h6 := h5.extend
  rw [r5] at h6
  have h7 := h6.extend
  rw [r6] at h7
  have h8 := h7.extend
  rw [r7] at h8
  refine ⟨⟨q8,?_,h8⟩,?_⟩
  · intro i hi
    by_cases hl : i<n
    · have := h.band i hl
      unfold Cleared at this ⊢
      omega
    obtain ⟨t,rfl⟩ := Nat.le.dest (by omega : n≤i)
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];unfold Cleared;omega
    · rw [q1.1];unfold Cleared;omega
    · rw [q2.1];unfold Cleared;omega
    · rw [q3.1];unfold Cleared;omega
    · rw [q4.1];unfold Cleared;omega
    · rw [q5.1];unfold Cleared;omega
    · rw [q6.1];unfold Cleared;omega
    · rw [q7.1];unfold Cleared;omega
  · rewrite [pay f7,pay f6,pay f5,pay f4,pay f3,pay f2,pay f1,pay f0]
    change reach s n+0+0+1+1+1+1+1+1=reach s n+6
    omega

#print axioms eight
end LangtonsAnt.Oblique.Clock.Snow.Rail

/-!
# Transfer a finite opening to a longer line

A line contains points (a−2j−2,0) for 0≤j<k. Adding further
sites behind the current left frontier leaves the past unchanged.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Rail
open Ink Survey

def line (a : Int) (d : Direction) (k : Nat) : FiniteState :=
  ⟨(List.range k).map (fun (j : Nat) => (a-2*(j:Int)-2,0)),(0,0),d⟩

variable {s t : State} {T k i n m : Nat} {x a : Int} {d : Direction} {p : Point}

theorem size (a : Int) (d : Direction) (k : Nat) : (line a d k).black.length=k := by
  simp [line]

theorem distinct (a : Int) (d : Direction) (k : Nat) : (line a d k).black.Nodup := by
  unfold line
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp
  intro i j hij he
  have := (Prod.mk.inj he).1
  omega

theorem on_line : (line a d k).toState.board p=true ↔
    ∃ j : Nat, j<k ∧ (a-2*(j:Int)-2,0)=p := by
  change decide (p∈(List.range k).map (fun (j : Nat) => (a-2*(j:Int)-2,0)))=true ↔ _
  simp only [decide_eq_true_eq,List.mem_map,List.mem_range]

theorem off_line (h : p.2≠0 ∨ p.1%2≠a%2) :
    (line a d k).toState.board p=false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨j,_,rfl⟩ := on_line.mp he
  omega

private theorem same_poses (hm : Footprint.Match s t) (h : Same s t n) (hi : i≤n) :
    Footprint.Match (run s i) (run t i) := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    have hp := ih (by omega)
    have he := h i (by omega)
    unfold readColor at he
    rw [←hp.1] at he
    exact Footprint.advance hp he

private theorem same_count (hm : Footprint.Match s t) (h : Same s t n) :
    reach s n=reach t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : Survey.fresh s n=Survey.fresh t n := by
      apply Bool.eq_iff_iff.mpr
      rw [fresh_iff,fresh_iff]
      have hn := (same_poses hm h (by omega : n≤n+1)).1
      constructor
      · intro hf i hi he
        apply hf i hi
        rw [(same_poses hm h (by omega : i≤n+1)).1,hn]
        exact he
      · intro hf i hi he
        apply hf i hi
        rw [←(same_poses hm h (by omega : i≤n+1)).1,←hn]
        exact he
    rw [pay he,pay (show Survey.fresh t n=Survey.fresh t n from rfl),ih (h.shorten (by omega))]

theorem Ready.transfer (h : Ready s n x) (hm : Footprint.Match s t)
    (hb : ∀ p, Cleared x p → s.board p=t.board p) :
    Ready t n x ∧ reach t n=reach s n := by
  have he : Same s t n := (Clock.same_iff hm).mpr (fun i hi => hb _ (h.band i hi))
  refine ⟨⟨?_,?_,?_⟩,(same_count hm he).symm⟩
  · have hh := same_poses hm he (Nat.le_refl _)
    exact ⟨hh.1.symm.trans h.pose.1,hh.2.symm.trans h.pose.2⟩
  · intro i hi
    rw [←(same_poses hm he (Nat.le_of_lt hi)).1]
    exact h.band i hi
  · obtain ⟨j,hj,hx⟩ := h.cue
    refine ⟨j,hj,?_⟩
    intro i hi
    rw [read_add,←he _ (by omega),←read_add]
    exact hx i hi

theorem extend_line (h : Ready (line a d m).toState T (a-2*(m:Int))) (hk : m≤k) :
    Ready (line a d k).toState T (a-2*(m:Int)) ∧
    reach (line a d k).toState T=reach (line a d m).toState T := by
  apply h.transfer (t:=(line a d k).toState) ⟨rfl,rfl⟩
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [on_line,on_line]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨j,by omega,he⟩
  · rintro ⟨j,hj,rfl⟩
    unfold Cleared at hp
    exact ⟨j,by omega,rfl⟩

#print axioms distinct
#print axioms Ready.transfer
#print axioms extend_line
end LangtonsAnt.Oblique.Clock.Snow.Rail

/-!
# Repetition and the two openings
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Rail
open Survey

variable {T m : Nat} {a : Int} {d : Direction}

theorem propagate (h : Ready (line a d m).toState T (a-2*(m:Int))) (k : Nat) :
    Ready (line a d (m+k)).toState (T+8*k) (a-2*(↑(m+k):Int)) ∧
    reach (line a d (m+k)).toState (T+8*k)=reach (line a d m).toState T+6*k := by
  let s := (line a d (m+k)).toState
  have walk (i : Nat) (hi : i≤k) :
      Ready s (T+8*i) (a-2*(↑(m+i):Int)) ∧
      reach s (T+8*i)=reach (line a d m).toState T+6*i := by
    induction i with
    | zero => exact extend_line h (Nat.le_add_right m k)
    | succ i ih =>
      obtain ⟨hf,hv⟩ := ih (by omega)
      have hb : s.board (a-2*(↑(m+i):Int)-2,0)=true :=
        on_line.mpr ⟨m+i,by omega,rfl⟩
      obtain ⟨hn,hc⟩ := eight hf
        (off_line (by omega)) (off_line (by omega)) hb
        (off_line (by omega)) (off_line (by omega)) (off_line (by omega))
      rw [show T+8*(i+1)=T+8*i+8 by omega,
        show a-2*(↑(m+(i+1)):Int)=a-2*(↑(m+i):Int)-2 by omega]
      refine ⟨hn,?_⟩
      rw [hc,hv]
      omega
  exact walk k (Nat.le_refl _)

set_option maxHeartbeats 1200000 in
private theorem openingEven :
    Ready (line 0 .north 0).toState 8 (0-2*(↑(0:Nat):Int)) ∧
    reach (line 0 .north 0).toState 8=7 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold At;decide +kernel
  · have h : ∀ j : Fin 8, Cleared (0-2*(↑(0:Nat):Int)) (run (line 0 .north 0).toState j.val).pos := by
      unfold Cleared
      decide +kernel
    exact fun i hi => h ⟨i,hi⟩
  · refine ⟨4,rfl,?_⟩
    intro i hi
    change i<4 at hi
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel

set_option maxHeartbeats 1200000 in
private theorem openingOdd :
    Ready (line 1 .west 1).toState 11 (1-2*(↑(1:Nat):Int)) ∧
    reach (line 1 .west 1).toState 11=10 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold At;decide +kernel
  · have h : ∀ j : Fin 11, Cleared (1-2*(↑(1:Nat):Int)) (run (line 1 .west 1).toState j.val).pos := by
      unfold Cleared
      decide +kernel
    exact fun i hi => h ⟨i,hi⟩
  · refine ⟨7,rfl,?_⟩
    intro i hi
    change i<4 at hi
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel

def evenLine (k : Nat) := line 0 .north k
def oddLine (k : Nat) := line 1 .west k

theorem even (k : Nat) :
    (evenLine k).black.Nodup ∧ (evenLine k).black.length=k ∧
    Ready (evenLine k).toState (8*k+8) (-2*(k:Int)) ∧
    reach (evenLine k).toState (8*k+8)=6*k+7 ∧
    white (evenLine k).toState (8*k+8)=5*k+7 := by
  refine ⟨distinct _ _ _,size _ _ _,?_⟩
  have h := propagate openingEven.1 k
  rw [openingEven.2,Nat.zero_add,Nat.add_comm 8,Nat.add_comm 7,
    show (0:Int)-2*(k:Int) = -2*(k:Int) by omega] at h
  refine ⟨h.1,h.2,?_⟩
  have hv : reach (evenLine k).toState (8*k+8)=6*k+7 := h.2
  have hu := bound (evenLine k).toState (8*k+8)
  have hl := charge (s:=(evenLine k).toState) (ps:=(evenLine k).black)
    (fun _ hp => of_decide_eq_true hp) (8*k+8)
  rw [show (evenLine k).black.length=k from size _ _ _] at hl
  omega

theorem odd {k : Nat} (hk : 0<k) :
    (oddLine k).black.Nodup ∧ (oddLine k).black.length=k ∧
    Ready (oddLine k).toState (8*k+3) (1-2*(k:Int)) ∧
    reach (oddLine k).toState (8*k+3)=6*k+4 ∧
    white (oddLine k).toState (8*k+3)=5*k+4 := by
  refine ⟨distinct _ _ _,size _ _ _,?_⟩
  have h := propagate openingOdd.1 (k-1)
  rw [openingOdd.2,show 1+(k-1)=k by omega,show 11+8*(k-1)=8*k+3 by omega,
    show 10+6*(k-1)=6*k+4 by omega] at h
  refine ⟨h.1,h.2,?_⟩
  have hv : reach (oddLine k).toState (8*k+3)=6*k+4 := h.2
  have hu := bound (oddLine k).toState (8*k+3)
  have hl := charge (s:=(oddLine k).toState) (ps:=(oddLine k).black)
    (fun _ hp => of_decide_eq_true hp) (8*k+3)
  rw [show (oddLine k).black.length=k from size _ _ _] at hl
  omega

#print axioms propagate
#print axioms even
#print axioms odd
end LangtonsAnt.Oblique.Clock.Snow.Rail
