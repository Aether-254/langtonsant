import HairpinGap

/-! ### WeaveLane -/
/-!
# A staircase with a longitudinal detour

After the initial south edge, locations P and Q on row -k-1
alternate. The first horizontal move is east. Take a pairs west,
south and then resume east, south. Each inserted pair shifts the
far endpoint by (-1,-1), preserving the transverse coordinate x-y.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Weave
open TimeReversal Onset Onset.Cost Plate Plane

def east (a k : Nat) := decide (k=0 ∨ a<k)
def x (a k : Nat) : Int := (k:Int)-2*min a (k-1)
def P (a k : Nat) : Point := (x a k,-(k:Int)-1)
def Q (a k : Nat) : Point := (x a (k+1),-(k:Int)-1)
def hd (b : Bool) := if b then Direction.east else .west
def pt (a m : Nat) := if m%2=0 then P a (m/2) else Q a (m/2)
def dir (a m : Nat) := if m%2=0 then Direction.south else hd (east a (m/2))
def ink (a m : Nat) := if m%2=0 then east a (m/2) else !(east a (m/2))

variable {a n m k l : Nat} {B : Board}

theorem stride (a k : Nat) :
    x a (k+1)=x a k+(if east a k then 1 else -1) := by
  simp only [x,east,decide_eq_true_eq]
  split <;> omega

theorem columns (a k : Nat) : x a k≠x a (k+1) := by
  rw [stride]
  split <;> omega

theorem separate (h : pt a m=pt a l) : m=l := by
  have hh : m/2=l/2 := by
    have hy := congrArg Prod.snd h
    unfold pt at hy
    split at hy <;> split at hy <;> simp only [P,Q] at hy <;> omega
  have hx := congrArg Prod.fst h
  unfold pt at hx
  rw [hh] at hx
  have he := columns a (l/2)
  split at hx <;> split at hx <;> simp only [P,Q] at hx <;> omega

theorem sweep (a m : Nat) :
    turn (ink a m) (dir a m)=dir a (m+1) ∧
    move (pt a m) (dir a (m+1))=pt a (m+1) := by
  by_cases h : m%2=0
  · have hs : (m+1)%2≠0 := by omega
    simp only [pt,dir,ink,ite_eq_left h,ite_eq_right hs,show (m+1)/2=m/2 by omega]
    unfold P Q
    rw [stride]
    cases east a (m/2) <;> simp [hd,turn,Direction.left,Direction.right,move] <;> omega
  · have hs : (m+1)%2=0 := by omega
    simp only [pt,dir,ink,ite_eq_right h,ite_eq_left hs,show (m+1)/2=m/2+1 by omega]
    cases east a (m/2) <;> simp [hd,turn,Direction.left,Direction.right,move,P,Q] <;> omega

def Painted (B : Board) (a n : Nat) := ∀ m, m<n → B (pt a m)=ink a m

theorem trace (h : Painted B a n) (hm : m≤n) :
    (run (post B) m).pos=pt a m ∧ (run (post B) m).dir=dir a m ∧
    ∀ p, (∀ j, j<m → p≠pt a j) → (run (post B) m).board p=B p := by
  induction m with
  | zero =>
    refine ⟨?_,rfl,fun _ _ => rfl⟩
    simp [post,pt,P,x]
  | succ m ih =>
    obtain ⟨hp,hd,he⟩ := ih (by omega)
    have hb := he (pt a m) (fun _ hj eq => by have := separate eq;omega)
    have hx := (sweep a m).1
    rw [run_succ]
    constructor
    · simp only [step,hp,hd,hb,h m hm,hx]
      exact (sweep a m).2
    constructor
    · simp only [step,hp,hd,hb,h m hm,hx]
    intro p hq
    simp only [step,hp]
    rw [flip_other _ (hq m (by omega))]
    exact he _ (fun _ hj => hq _ (by omega))

theorem read (h : Painted B a n) (hm : m<n) : readColor (post B) m=ink a m := by
  obtain ⟨hp,_,he⟩ := trace h (Nat.le_of_lt hm)
  rw [readColor,hp,he _ (fun _ hj eq => by have := separate eq;omega)]
  exact h m hm

structure Plan where
  n : Nat
  a : Nat
  even : Bool
  short : Bool
  width : a+2≤n
  wide : a+3≤n ∨ even=true ∨ short=true
  edge : short=true → a=0 ∧ even=false

def jph (short : Bool) := if short then 2 else 80
def iph (even : Bool) := if even then 67 else 70
def stop (even : Bool) := if even then Direction.east else .south

namespace Plan
variable (c : Plan)
def N := if c.even then 2*c.n+1 else 2*c.n
def tip := pt c.a c.N
def L : Int := if c.short then -8 else -6
def R : Int := 2*((c.n:Int)-c.a)+(if c.even then 1 else -1)
def left := jph c.short
def right := iph c.even
def face := stop c.even

theorem large : 4≤c.N := by
  have := c.width
  unfold N
  split <;> omega

theorem gap : 11≤c.R-c.L := by
  have a := c.width
  have b := c.wide
  cases he : c.even <;> cases hs : c.short <;> simp [R,L,he,hs] at b ⊢ <;> omega

theorem finish :
    dir c.a c.N=c.face ∧ ink c.a (c.N-1)=c.even ∧
    c.tip=(if c.even then Q c.a c.n else P c.a c.n) := by
  have hn := c.width
  cases he : c.even
  · simp only [face,stop,tip,dir,ink,pt,N,he,Bool.false_eq_true,ite_false]
    rw [show 2*c.n%2=0 by omega,show 2*c.n/2=c.n by omega,
      show (2*c.n-1)%2=1 by omega,show (2*c.n-1)/2=c.n-1 by omega]
    simp [east,show c.a<c.n-1 by omega]
  · simp only [face,stop,tip,dir,ink,pt,N,he,ite_true]
    rw [show (2*c.n+1)%2=1 by omega,show (2*c.n+1)/2=c.n by omega,
      show 2*c.n+1-1=2*c.n by omega,show 2*c.n%2=0 by omega,show 2*c.n/2=c.n by omega]
    simp [hd,east,show c.a<c.n by omega]
end Plan

end LangtonsAnt.Bilateral.Hairpin.Weave

/-! ### WeaveRails -/
/-!
# Proof of clearance on both infinite masks

Normalize to common drift (2,2), so the transverse level is x-y.
Only the two innermost diagonals are near the final mask. On the
initial side use closure of the query set under positive drift:
holes on two consecutive rows imply holes behind them forever.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Weave
open TimeReversal Onset Onset.Cost Plate Plane

def height (p : Point) := p.1-p.2

def vacancies : List Point :=
  [(0,-1),(1,-1),(0,-2),(1,-2),(2,-2),(-1,-3),(0,-3),(1,-3)]

def pockets (even : Bool) : List Point :=
  if even then [(-1,0)] else [(-1,1),(0,1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem gates :
    (∀ b : Bool, 0<jph b ∧ jph b<104 ∧ orient (jph b) .north=.south ∧
      rank (jph b)=(if b then 8 else 6) ∧ certifiedColor (jph b+103)=true ∧
      ∀ p ∈ vacancies, ¬live (jph b) .north p) ∧
    (∀ b : Bool, 0<iph b ∧ iph b<104 ∧ orient (iph b) (stop b)=.south ∧
      rank (iph b)=(if b then 1 else 2) ∧ (!certifiedColor (iph b+103))=b ∧
      ∀ p ∈ pockets b, ¬live (iph b) (stop b) p) := by
  decide +kernel

variable {i m : Nat} {p : Point} {d : Direction}

theorem level (ho : orient i d=.south) (h : live i d p) :
    0≤height p+rank i ∧ height p+rank i≤10 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨a,b,_⟩ := digits.1 ⟨(i+k)%104,by omega⟩
  rw [point_eq,original,ho] at hk
  simp only [height,rank,dial,point,place,inverseRotation,rotatePoint,addPoint,
    Prod.mk.injEq] at a b hk ⊢
  omega

theorem shifts (ho : orient i d=.south) (h : live i d p) (k : Nat) :
    live i d (addPoint p (2*(k:Int),2*(k:Int))) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+104*k,?_⟩
  rw [point_eq,original,ho] at hn ⊢
  rw [point,show (i+(n+104*k))%104=(i+n)%104 by omega,
    show (i+(n+104*k))/104=(i+n)/104+k by omega]
  apply Prod.ext <;>
    simp only [point,place,inverseRotation,rotatePoint,addPoint,Prod.mk.injEq] at hn ⊢ <;> omega

namespace Plan
variable (c : Plan)

theorem near_ceiling (h : live c.left .north p) : height p≤c.L+10 := by
  have ha := gates.1 c.short
  have hb := (level ha.2.2.1 h).2
  rw [ha.2.2.2.1] at hb
  unfold L
  split <;> split at hb <;> omega

theorem low_ladder (h : live c.left .north p) (hy : p.2≤ -2)
    (hx : 2≤height p) : False := by
  have ha := gates.1 c.short
  have hu := c.near_ceiling h
  have hb : height p≤4 := by unfold L at hu;split at hu <;> omega
  let k := (-2-p.2).toNat/2
  have he : addPoint p (2*(k:Int),2*(k:Int)) ∈ vacancies := by
    simp only [vacancies,List.mem_cons,List.not_mem_nil,or_false,addPoint,Prod.mk.injEq]
    unfold k
    unfold height at hx hb
    omega
  exact ha.2.2.2.2.2 _ he (shifts ha.2.2.1 h k)

theorem free_left (m : Nat) : ¬live c.left .north (pt c.a m) := by
  intro h
  by_cases hk : m/2=0
  · have ht := (gates.1 c.short).2.2.2.2.2
    refine ht _ ?_ h
    rw [pt,hk]
    split
    · have he : P c.a 0=(0,-1) := by simp [P,x]
      rw [he];decide
    · have he : Q c.a 0=(1,-1) := by simp [Q,x]
      rw [he];decide
  · apply c.low_ladder h <;> unfold pt <;>
      split <;> simp only [P,Q,x,height] <;> omega

theorem tip_rank : height c.tip-rank c.right=c.R := by
  have ha := c.width
  rw [c.finish.2.2,right,(gates.2 c.even).2.2.2.1]
  unfold R
  split <;> simp only [height,P,Q,x] <;> omega

theorem far_floor (h : live c.right c.face (subPoint p c.tip)) :
    c.R≤height p := by
  have hx := (level (gates.2 c.even).2.2.1 h).1
  have hy := c.tip_rank
  simp only [height,subPoint,right] at hx hy ⊢
  omega

set_option maxHeartbeats 1200000 in
theorem end_holes (hm : m<c.N) (hx : c.R≤height (pt c.a m)) :
    subPoint (pt c.a m) c.tip ∈ pockets c.even := by
  have ha := c.width
  have hp : c.a≤m/2-1 := by
    by_cases hz : c.a=0
    · omega
    by_cases hg : c.a≤m/2-1
    · exact hg
    have hk : m/2≤c.a := by omega
    have hr : 5≤c.R := by
      have hs : c.short≠true := fun he => hz (c.edge he).1
      have hg' := c.gap
      rw [L,ite_eq_right hs] at hg'
      omega
    have hu' : height (pt c.a m)≤3 := by
      unfold pt
      split
      · simp only [height,P,x,Nat.min_eq_right (show m/2-1≤c.a by omega)]
        omega
      · simp only [height,Q,x,Nat.add_sub_cancel,Nat.min_eq_right hk]
        omega
    omega
  have plain (r : Nat) (hh : c.a≤r-1) :
      x c.a r=(r:Int)-2*(c.a:Int) := by
    rw [x,Nat.min_eq_left hh]
  have hmP := plain (m/2) hp
  have hmQ := plain (m/2+1) (by omega)
  have hnP := plain c.n (by omega)
  have hnQ := plain (c.n+1) (by omega)
  rw [c.finish.2.2]
  unfold N at hm
  unfold R at hx
  cases he : c.even <;>
    simp only [he,pockets,Bool.false_eq_true,ite_true,ite_false] at hm hx ⊢ <;>
    unfold pt at hx ⊢ <;> split at hx <;> split <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,subPoint,P,Q,height,Prod.mk.injEq,hmP,hmQ,hnP,hnQ]
      at hx ⊢ <;> omega

theorem free_right (hm : m<c.N) :
    ¬live c.right c.face (subPoint (pt c.a m) c.tip) := by
  intro h
  exact (gates.2 c.even).2.2.2.2.2 _ (c.end_holes hm (c.far_floor h)) h

theorem apart (h : live c.left .north p)
    (g : live c.right c.face (subPoint p c.tip)) : False := by
  have ha := c.near_ceiling h
  have hb := c.far_floor g
  have hc := c.gap
  omega

end Plan
end LangtonsAnt.Bilateral.Hairpin.Weave

/-! ### WeaveTrace -/
/-!
# A finite common board for the two tails and the entire middle

Use three sets of marks: a backward phase mask, the translated
forward phase mask and precisely the black interior reads. The
latter path has no repeated positions. Its sites are invisible
to both infinite phase tests.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Weave.Plan
open TimeReversal Onset Onset.Cost Plate Plane

variable (c : Plan)

def turns := ((List.range c.N).filter (ink c.a)).map (pt c.a)
def plate := (film c.right c.face).map (addPoint c.tip)
def paint : Board := fun p => decide (p ∈ fore c.left ++ c.plate ++ c.turns)
def beginAt : State := reverseC (start c.paint)

theorem membership (p : Point) : c.paint p=true ↔
    p ∈ fore c.left ∨ subPoint p c.tip ∈ film c.right c.face ∨
      ∃ m, m<c.N ∧ ink c.a m=true ∧ pt c.a m=p := by
  have h : p ∈ c.plate ↔ subPoint p c.tip ∈ film c.right c.face := by
    rw [plate,List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [subPoint_addPoint]
    · exact fun hx => ⟨_,hx,by apply Prod.ext <;> simp only [subPoint,addPoint] <;> omega⟩
  simp only [paint,decide_eq_true_iff,List.mem_append,h,turns,List.mem_map,
    List.mem_filter,List.mem_range,and_assoc,or_assoc]

theorem finite : FiniteSupport c.beginAt.board := by
  apply reverseC_finiteSupport (s:=start c.paint)
  exact ⟨_,fun _ h => of_decide_eq_true h⟩

theorem left_bound : c.left<104 := (gates.1 c.short).2.1
theorem right_bound : c.right<104 := (gates.2 c.even).2.1

theorem available : Painted c.paint c.a c.N := by
  intro k hk
  apply Bool.eq_iff_iff.mpr
  rw [c.membership]
  constructor
  · rintro (h|h|⟨m,_,he,hp⟩)
    · exact (c.free_left k (film_active c.left_bound h)).elim
    · exact (c.free_right hk (film_active c.right_bound h)).elim
    · rwa [← separate hp]
  · exact fun he => Or.inr (Or.inr ⟨k,hk,he,rfl⟩)

theorem rear : Cycle (start c.paint) c.left := by
  apply (centered (d:=.north) c.left_bound rfl rfl).mpr
  intro p hp
  change c.paint p=true ↔ p ∈ fore c.left
  rw [c.membership]
  constructor
  · rintro (h|h|⟨m,_,_,rfl⟩)
    · exact h
    · exact (c.apart hp (film_active c.right_bound h)).elim
    · exact (c.free_left m hp).elim
  · exact Or.inl

theorem reaches : run c.beginAt (c.N+1)=run (post c.paint) c.N := by
  rw [← step_run,beginAt,initial]

theorem arrives :
    (run c.beginAt (c.N+1)).pos=c.tip ∧ (run c.beginAt (c.N+1)).dir=c.face := by
  rw [c.reaches]
  obtain ⟨a,b,_⟩ := trace c.available (Nat.le_refl _)
  exact ⟨a,b.trans c.finish.1⟩

theorem front : Cycle (run c.beginAt (c.N+1)) c.right := by
  rw [centered_at c.right_bound,c.arrives.1,c.arrives.2,c.reaches]
  intro p hp
  have hx : ∀ j, j<c.N → p≠pt c.a j := by
    rintro j hj rfl
    exact c.free_right hj hp
  rw [(trace c.available (Nat.le_refl _)).2.2 p hx,c.membership]
  constructor
  · rintro (h|h|⟨m,hm,_,he⟩)
    · exact (c.apart (film_active c.left_bound h) hp).elim
    · exact h
    · exact (hx m hm he.symm).elim
  · exact fun he => Or.inr (Or.inl he)

theorem inward : Cycle (reverseC c.beginAt) c.left := by
  rw [beginAt,reverseC_involutive]
  exact c.rear

theorem left_frame : Frame (reverseC c.beginAt) .south c.L := by
  have h := Plane.frame c.left_bound c.inward
  have he : measure .south (0,0)-rank c.left=c.L := by
    rw [left,(gates.1 c.short).2.2.2.1]
    unfold L
    cases c.short <;> decide
  rw [beginAt,reverseC_involutive] at h ⊢
  change Frame _ (orient (jph c.short) .north)
    (measure (orient (jph c.short) .north) (0,0)-rank c.left) at h
  rwa [(gates.1 c.short).2.2.1,he] at h

theorem right_frame : Frame (run c.beginAt (c.N+1)) .south c.R := by
  have h := Plane.frame c.right_bound c.front
  have ho : orient c.right c.face=.south := (gates.2 c.even).2.2.1
  have hh : measure .south c.tip=height c.tip := by
    simp only [Plane.measure,height,rotatePoint,inverseRotation];omega
  rwa [c.arrives.1,c.arrives.2,ho,hh,c.tip_rank] at h

theorem joined : Joined c.beginAt (c.N+1) .south c.L c.R :=
  ⟨c.left_frame,c.right_frame⟩

theorem far_read :
    readColor c.beginAt (c.N+1-1)=(!certifiedColor (c.right+103)) := by
  have he : readColor c.beginAt (1+(c.N-1))=ink c.a (c.N-1) := by
    rw [← read_after]
    change readColor (step (reverseC (start c.paint))) (c.N-1)=_
    rw [initial]
    exact read c.available (by have := c.large;omega)
  rw [show 1+(c.N-1)=c.N+1-1 by have := c.large;omega,c.finish.2.1] at he
  exact he.trans (gates.2 c.even).2.2.2.2.1.symm

theorem near_read :
    readColor (returning c.beginAt (c.N+1)) (c.N+1-1)=(!certifiedColor (c.left+103)) := by
  have he : readColor c.beginAt 1=true := by
    have hx := read c.available (by have := c.large;omega : 0<c.N)
    have ht : ink c.a 0=true := by simp [ink,east]
    rw [ht] at hx
    rw [show 1=1+0 by decide,← read_after]
    change readColor (step (reverseC (start c.paint))) 0=true
    rw [initial]
    exact hx
  have h := read_reverseC_run c.beginAt 1 c.N
  rw [Nat.add_comm 1,he] at h
  rw [returning,Nat.add_sub_cancel,left,(gates.1 c.short).2.2.2.2.1]
  exact h

theorem witness : Witness c.beginAt (c.N+1) .south c.L c.R (c.N+1) (c.N+1) := by
  have hf := mismatch (Nat.succ_pos c.N) (gates.2 c.even).1 c.right_bound
    c.front c.right_frame.law c.far_read
  have hh : run (returning c.beginAt (c.N+1)) (c.N+1)=reverseC c.beginAt :=
    reverse_after _ _
  have hb := mismatch (s:=returning c.beginAt (c.N+1)) (v:=drift .south)
    (Nat.succ_pos c.N) (gates.1 c.short).1 c.left_bound
    (by rw [hh];exact c.inward) (by rw [hh];exact c.left_frame.law) c.near_read
  exact ⟨c.finite,c.joined,hf.1,hb.1⟩

end LangtonsAnt.Bilateral.Hairpin.Weave.Plan

/-! ### WeaveSpectrum -/
/-!
# Exact joint spectrum above the strip-intersection threshold

Fix the edge budget, both physical clocks, and the absolute offset.
Once the two closed eleven-level strips are disjoint, the trimming,
parity and endpoint bounds are the only restrictions.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Weave
open Onset Plane

variable {t T A B D : Nat}

def CoreCase (t D : Nat) :=
  ∃ (s : State) (q : Direction) (L R : Int), Witness s t q L R t t ∧ (R-L).natAbs=D

theorem Plan.realize (c : Plan) (ht : c.N+1=t) (hh : c.R-c.L=(D:Int)) :
    CoreCase t D := by
  rw [← ht]
  exact ⟨_,_,_,_,c.witness,by omega⟩

theorem core_case (hd : 11≤D) (ho : D%2=1) (ht : D≤top t) :
    CoreCase t D := by
  by_cases he : D=top t
  · obtain ⟨s,h⟩ := peak (by unfold top at ht;omega : 3≤t)
    exact ⟨_,_,_,_,h,by omega⟩
  unfold top at he ht
  by_cases ha : t%2=0
  · let n := (t-2)/2
    let a := (t+5-D)/2
    have hw : a+2≤n := by unfold n a;omega
    let c : Plan := ⟨n,a,true,false,hw,Or.inr (Or.inl rfl),by intro h;contradiction⟩
    apply c.realize
    · simp [Plan.N,c,n] <;> omega
    · simp [Plan.R,Plan.L,c,n,a] <;> omega
  · by_cases hs : D=t+6
    · let n := (t-1)/2
      have hw : 0+2≤n := by unfold n;omega
      let c : Plan := ⟨n,0,false,true,hw,Or.inr (Or.inr rfl),fun _ => ⟨rfl,rfl⟩⟩
      apply c.realize
      · simp [Plan.N,c,n] <;> omega
      · simp [Plan.R,Plan.L,c,n] <;> omega
    · let n := (t-1)/2
      let a := (t+4-D)/2
      have hw : a+3≤n := by unfold n a;omega
      let c : Plan := ⟨n,a,false,false,by omega,Or.inl hw,by intro h;contradiction⟩
      apply c.realize
      · simp [Plan.N,c,n] <;> omega
      · simp [Plan.R,Plan.L,c,n,a] <;> omega

def Possible (T A B D : Nat) :=
  ∃ (s : State) (q : Direction) (L R : Int), Witness s T q L R A B ∧ (R-L).natAbs=D

def Conditions (T A B D : Nat) :=
  A≤T ∧ B≤T ∧ T+3≤A+B ∧ D%2=1 ∧ D≤top (A+B-T)

theorem necessary {s : State} {q : Direction} {L R : Int}
    (h : Joined s T q L R) (hf : Physical s A) (hb : Physical (returning s T) B) :
    Conditions T A B (R-L).natAbs := by
  obtain ⟨ha,hb',ht,_⟩ := exact_core h hf hb
  have hu := (clock_price h hf hb).2.1
  have ho := h.odd
  exact ⟨ha,hb',ht,by omega,hu⟩

theorem spectrum (hd : 11≤D) :
    Possible T A B D ↔ Conditions T A B D := by
  constructor
  · rintro ⟨_,_,_,_,h,rfl⟩
    exact necessary h.joined h.forward h.backward
  · rintro ⟨ha,hb,ht,ho,hu⟩
    obtain ⟨s,q,L,R,h,he⟩ := core_case hd ho hu
    obtain ⟨r,g⟩ := h.pad (T-B) (T-A)
    rw [show A+B-T+(T-B)+(T-A)=T by omega,show A+B-T+(T-B)=A by omega,
      show A+B-T+(T-A)=B by omega] at g
    exact ⟨_,_,_,_,g,he⟩

/-- Existence without imposing any support hypothesis. -/
def Unrestricted (T A B D : Nat) :=
  ∃ (s : State) (q : Direction) (L R : Int), Joined s T q L R ∧ Physical s A ∧
    Physical (returning s T) B ∧ (R-L).natAbs=D

theorem unrestricted (hd : 11≤D) :
    Unrestricted T A B D ↔ Conditions T A B D := by
  constructor
  · rintro ⟨s,q,L,R,h,hf,hb,rfl⟩
    exact necessary h hf hb
  · intro hc
    obtain ⟨s,q,L,R,h,e⟩ := (spectrum hd).mpr hc
    exact ⟨s,q,L,R,h.joined,h.forward,h.backward,e⟩

theorem finite_replacement (hd : 11≤D) :
    Unrestricted T A B D ↔ Possible T A B D :=
  (unrestricted hd).trans (spectrum hd).symm

theorem exact_clocks (hd : 11≤D) : Possible T T T D ↔ D%2=1 ∧ D≤top T := by
  rw [spectrum hd,Conditions,show T+T-T=T by omega]
  unfold top
  omega

end LangtonsAnt.Bilateral.Hairpin.Weave
