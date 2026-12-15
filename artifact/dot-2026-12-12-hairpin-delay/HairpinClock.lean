import BilateralPairs

/-!
# Standard tails with the same outward direction

A bridge has a backward standard highway at its left endpoint and
a forward one at its right endpoint. Both translate immediately by
the same period-104 displacement. Outward measurements differ from
the two forward-time velocities by a sign on the backward side.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost

def Bridge (s : State) (n : Nat) :=
  Tail (reverseC s) ∧ Tail (run s n) ∧
  ∃ v, HighwayFrom (reverseC s) 0 104 v ∧ HighwayFrom (run s n) 0 104 v

theorem centered_at {s : State} {i : Nat} (hi : i<104) :
    Cycle s i ↔ ∀ p, live i s.dir (subPoint p s.pos) →
      (s.board p=true ↔ subPoint p s.pos ∈ film i s.dir) := by
  let z := translate (negPoint s.pos) s
  have hp : z.pos=(0,0) := by
    change addPoint (negPoint s.pos) s.pos=(0,0)
    apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
  have hc : Cycle s i ↔ Cycle z i := by simp only [z,Cycle,translate_readColor]
  have hb : ∀ p, z.board (subPoint p s.pos)=s.board p := by
    intro p
    change s.board (subPoint (subPoint p s.pos) (negPoint s.pos))=s.board p
    exact congrArg s.board (by apply Prod.ext <;> simp [subPoint,negPoint] <;> omega)
  rw [hc,centered (d:=s.dir) hi hp rfl]
  constructor
  · intro h p ha
    rw [← hb p]
    exact h _ ha
  · intro h p ha
    have he : subPoint (addPoint s.pos p) s.pos=p := subPoint_addPoint _ _
    have hh := h (addPoint s.pos p)
    rw [he] at hh
    have hv := hb (addPoint s.pos p)
    rw [he] at hv
    rw [hv]
    exact hh ha

end LangtonsAnt.Bilateral.Hairpin

/-!
# Two outward bands and their mandatory ink

At the left endpoint the reversed phase is 97, facing north.
At the right endpoint use phase 67 facing south (odd length) or
phase 70 facing west (even length). In all three cases the drift
is southeast. Compared to the respective heads, the necessary black
masks stop one diagonal short of the full live bound.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost

def exitPhase (e : Bool) := if e then 70 else 67
def exitDir (e : Bool) := if e then Direction.west else .south
def inlet := film 97 .north
def outlet (e : Bool) := film (exitPhase e) (exitDir e)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem checks :
    wind 97 .north=(2,-2) ∧
    (∀ j : Fin 104, -1≤weight (project 97 .north (dial j.val))) ∧
    inlet.length=14 ∧ (∀ p ∈ inlet, 0≤weight p) ∧ (0,0) ∉ inlet ∧
    (∀ e : Bool,
      wind (exitPhase e) (exitDir e)=(2,-2) ∧
      (∀ j : Fin 104, weight (project (exitPhase e) (exitDir e) (dial j.val))≤
        if e then 2 else 1) ∧
      (outlet e).length=(if e then 17 else 18) ∧
      (∀ p ∈ outlet e, weight p≤if e then 1 else 0)) ∧
    ¬RayHit 70 (original 70 .west (1,0)) ∧
    certifiedColor (97+103)=false ∧ certifiedColor (67+103)=false ∧
    certifiedColor (70+103)=true := by
  decide +kernel

theorem exit_lt (e : Bool) : exitPhase e<104 := by cases e <;> decide

theorem live_digit {i : Nat} {d : Direction} {p : Point}
    (h : weight (wind i d)=0) (ha : live i d p) :
    ∃ j : Fin 104, weight p=weight (project i d (dial j.val)) := by
  obtain ⟨j,_,he⟩ := (ray_iff _ _).mpr ha
  have hm : ∀ m, weight (project i d (place j.val m))=weight (project i d (dial j.val)) := by
    intro m
    unfold wind at h
    unfold project
    generalize orient i d=o at h ⊢
    cases o <;> simp only [place,dial,weight,subPoint,rotatePoint] at h ⊢ <;> omega
  refine ⟨j,?_⟩
  have hh := hm (indexFor j.val (original i d p))
  rwa [he,project_original] at hh

theorem left_bound {p : Point} (ha : live 97 .north p) : -1≤weight p := by
  obtain ⟨j,hj⟩ := live_digit (by rw [checks.1];decide) ha
  rw [hj]
  exact checks.2.1 j

theorem right_bound {e : Bool} {p : Point} (ha : live (exitPhase e) (exitDir e) p) :
    weight p≤if e then 2 else 1 := by
  have h := checks.2.2.2.2.2.1 e
  obtain ⟨j,hj⟩ := live_digit (by rw [h.1];decide) ha
  rw [hj]
  exact h.2.1 j

theorem hole : ¬live 70 .west (1,0) :=
  fun h => checks.2.2.2.2.2.2.1 ((ray_iff _ _).mpr h)

theorem hole_ink : (1,0) ∉ outlet true := by
  intro h
  exact hole (film_active (i:=70) (d:=.west) (by decide) h)

end LangtonsAnt.Bilateral.Hairpin

/-!
# Variable length staircase between two southeast drifts

Every two intermediate turns move one unit southwest. At stage k,
the first k black diagonal cells have been moved one unit east.
The two permanent masks lie strictly beyond the double-step lane.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open Onset Onset.Cost TimeReversal

def white (k : Nat) : Point := (-(k:Int),-(k:Int)-1)
def black (k : Nat) : Point := (-(k:Int)-1,-(k:Int)-1)
def tip (n : Nat) (e : Bool) := if e then black n else white n

def far (n : Nat) (e : Bool) := (outlet e).map (addPoint (tip n e))

theorem far_mem (n : Nat) (e : Bool) (p : Point) :
    p ∈ far n e ↔ subPoint p (tip n e) ∈ outlet e := by
  rw [far,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [subPoint_addPoint]
    exact hq
  · exact fun h => ⟨_,h,addPoint_subPoint _ _⟩

theorem far_level {n : Nat} {e : Bool} {p : Point} (h : p ∈ far n e) :
    weight p ≤ -2*(n:Int)-1 := by
  have ha := (checks.2.2.2.2.2.1 e).2.2.2 _ ((far_mem n e p).mp h)
  cases e <;> simp only [weight,subPoint,tip,white,black,ite_true,ite_false,
    Bool.false_eq_true] at ha ⊢ <;> omega

theorem near_level {p : Point} (h : p ∈ inlet) : 0≤weight p := checks.2.2.2.1 p h

def Rung (n k : Nat) (p : Point) :=
  (p.1=p.2 ∧ -(n:Int)≤p.1 ∧ p.1< -(k:Int)) ∨
  (p.1=p.2+1 ∧ -(k:Int)<p.1 ∧ p.1≤0)

instance (n k : Nat) (p : Point) : Decidable (Rung n k p) := by unfold Rung;infer_instance

def paper (n : Nat) (e : Bool) (k : Nat) : Board :=
  fun p => decide (p ∈ inlet ∨ Rung n k p ∨ p ∈ far n e)

def stage (n : Nat) (e : Bool) (k : Nat) : State :=
  ⟨paper n e k,white k,.south⟩

def between (n : Nat) (e : Bool) (k : Nat) : State :=
  ⟨flip (paper n e k) (white k),black k,.west⟩

variable {n k : Nat} {e : Bool}

theorem pale (hk : k<n ∨ k=n ∧ e=true) : paper n e k (white k)=false := by
  rw [paper,decide_eq_false_iff_not]
  rintro (h|h|h)
  · have := near_level h
    simp only [weight,white] at this
    omega
  · simp only [Rung,white] at h
    omega
  · have := far_level h
    simp only [weight,white] at this
    rcases hk with hl|⟨hkn,h₀⟩
    · omega
    subst n
    subst e
    apply hole_ink
    rw [far_mem] at h
    have he : subPoint (white k) (tip k true)=(1,0) := by
      apply Prod.ext <;> simp [subPoint,white,black,tip] <;> omega
    rwa [he] at h

theorem deep (e : Bool) (hk : k<n) : paper n e k (black k)=true := by
  rw [paper,decide_eq_true_iff]
  apply Or.inr
  apply Or.inl
  exact Or.inl ⟨rfl,by change -(n:Int)≤ -(k:Int)-1;omega,
    by change -(k:Int)-1 < -(k:Int);omega⟩

theorem distinct (k : Nat) : black k≠white k := by
  simp only [black,white,ne_eq,Prod.mk.injEq]
  omega

theorem moved (e : Bool) (hk : k<n) :
    flip (flip (paper n e k) (white k)) (black k)=paper n e (k+1) := by
  funext p
  by_cases hp : p=black k
  · subst p
    rw [flip_same,flip_other _ (distinct k),deep e hk]
    symm
    rw [paper]
    change decide _=false
    rw [decide_eq_false_iff_not]
    rintro (h|h|h)
    · have := near_level h
      simp only [weight,black] at this
      omega
    · simp only [Rung,black] at h
      omega
    · have := far_level h
      simp only [weight,black] at this
      omega
  rw [flip_other _ hp]
  by_cases hq : p=white k
  · subst p
    rw [flip_same,pale (Or.inl hk)]
    symm
    apply decide_eq_true
    right;left
    simp only [Rung,white]
    omega
  rw [flip_other _ hq]
  have he : Rung n k p ↔ Rung n (k+1) p := by
    rcases p with ⟨x,y⟩
    simp only [Rung,white,black,Prod.mk.injEq] at hp hq ⊢
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [paper,decide_eq_true_iff,he]

theorem turn_out (hk : k<n ∨ k=n ∧ e=true) :
    step (stage n e k)=between n e k := by
  simp only [stage,between,step,pale hk]
  <;> rfl

theorem turn_back (e : Bool) (hk : k<n) :
    step (between n e k)=stage n e (k+1) := by
  have he : move (black k) .south=white (k+1) := by
    apply Prod.ext <;> simp only [move,black,white] <;> omega
  simp only [between,step,stage,flip_other _ (distinct k),deep e hk,moved e hk]
  change State.mk _ (move (black k) .south) .south=_
  rw [he]

theorem read_back (e : Bool) (hk : k<n) :
    (between n e k).board (between n e k).pos=true := by
  change flip (paper n e k) (white k) (black k)=true
  rw [flip_other _ (distinct k),deep e hk]

end LangtonsAnt.Bilateral.Hairpin

/-!
# Exact finite seeds of the staircase family

The inlet, staircase and outlet lists are pairwise separated by
their transverse levels. The actual forward start toggles the
center of this board; it is an additional black cell.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open Onset Onset.Cost TimeReversal

def stairs (n : Nat) := (List.range n).map black

def core (n : Nat) (e : Bool) := (inlet ++ stairs n) ++ far n e

def marks (n : Nat) (e : Bool) : List Point := (0,0) :: core n e

def launch (n : Nat) (e : Bool) : State := reverseC (start (paper n e 0))

theorem stairs_mem (n : Nat) (p : Point) : p ∈ stairs n ↔ Rung n 0 p := by
  rw [stairs,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [List.mem_range] at hi
    exact Or.inl ⟨rfl,by change -(n:Int)≤ -(i:Int)-1;omega,
      by change -(i:Int)-1 < -(0:Int);omega⟩
  · intro h
    unfold Rung at h
    refine ⟨(-p.1-1).toNat,List.mem_range.mpr (by omega),?_⟩
    apply Prod.ext <;> simp only [black] <;> omega

theorem stairs_level {n : Nat} {p : Point} (h : p ∈ stairs n) :
    -2*(n:Int)≤weight p ∧ weight p≤ -2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hi
  simp only [weight,black]
  omega

theorem core_mem (n : Nat) (e : Bool) (p : Point) :
    p ∈ core n e ↔ paper n e 0 p=true := by
  rw [core,List.mem_append,List.mem_append,stairs_mem,paper,decide_eq_true_iff,or_assoc]

theorem centerpiece (n : Nat) (e : Bool) : (0,0) ∉ core n e := by
  rw [core,List.mem_append,List.mem_append]
  rintro ((h|h)|h)
  · exact checks.2.2.2.2.1 h
  · have := stairs_level h
    simp only [weight] at this
    omega
  · have := far_level h
    simp only [weight] at this
    omega

theorem marks_exact (n : Nat) (e : Bool) (p : Point) :
    p ∈ marks n e ↔ (launch n e).board p=true := by
  change p ∈ (0,0)::core n e ↔ flip (paper n e 0) (0,0) p=true
  rw [List.mem_cons,core_mem]
  by_cases he : p=(0,0)
  · subst p
    have ha := mt (core_mem n e (0,0)).mpr (centerpiece n e)
    rw [flip_same]
    cases hb : paper n e 0 (0,0)
    · simp
    · exact (ha hb).elim
  · rw [flip_other _ he,or_iff_right he]

theorem stairs_clean (n : Nat) : (stairs n).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j h he
  simp only [black,Prod.mk.injEq] at he
  exact h (by omega)

theorem far_clean (n : Nat) (e : Bool) : (far n e).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (film_nodup (exitPhase e) (exitDir e))
  intro p q h he
  apply h
  apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at he ⊢ <;> omega

theorem marks_clean (n : Nat) (e : Bool) : (marks n e).Nodup := by
  rw [marks,List.nodup_cons,core,List.nodup_append,List.nodup_append]
  refine ⟨centerpiece n e,⟨film_nodup 97 .north,stairs_clean n,?_⟩,far_clean n e,?_⟩
  · intro p hp q hq he
    subst q
    have h₀ := near_level hp
    have h₁ := stairs_level hq
    omega
  · intro p hp q hq he
    subst q
    have hl := far_level hq
    rcases List.mem_append.mp hp with h|h
    · have := near_level h;omega
    · have := stairs_level h;omega

def amount (n : Nat) (e : Bool) := if e then n+32 else n+33

theorem marks_length (n : Nat) (e : Bool) : (marks n e).length=amount n e := by
  rw [marks,List.length_cons,core,List.length_append,List.length_append,stairs,far,
    List.length_map,List.length_range,List.length_map,checks.2.2.1,(checks.2.2.2.2.2.1 e).2.2.1]
  cases e <;> simp [amount] <;> omega

theorem finite (n : Nat) (e : Bool) : FiniteSupport (launch n e).board :=
  ⟨marks n e,fun p hp => (marks_exact n e p).mpr hp⟩

end LangtonsAnt.Bilateral.Hairpin

/-!
# Certifying both infinite highway ends

The left live band never drops below level −1. The right live band
never rises above −2n. The additional last turn in the even case
flips a site never read in its future.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open Onset Onset.Cost TimeReversal

def span (n : Nat) (e : Bool) := if e then 2*n+2 else 2*n+1

def terminal (n : Nat) (e : Bool) :=
  if e then between n e n else stage n e n

variable {n k : Nat} {e : Bool}

theorem after_steps (n : Nat) (e : Bool) (k : Nat) (hk : k≤n) :
    run (launch n e) (2*k+1)=stage n e k := by
  induction k with
  | zero =>
    change step (reverseC (start (paper n e 0)))=stage n e 0
    rw [step_reverseC]
    rfl
  | succ k ih =>
    have hh : k<n := by omega
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,run_succ,run_succ,ih (by omega),
      turn_out (Or.inl hh),turn_back e hh]

theorem mid (hk : k<n ∨ k=n ∧ e=true) :
    run (launch n e) (2*k+2)=between n e k := by
  rw [show 2*k+2=2*k+1+1 by omega,run_succ,after_steps _ _ _ (by omega),turn_out hk]

theorem arrives (n : Nat) (e : Bool) :
    run (launch n e) (span n e)=terminal n e := by
  cases e
  · exact after_steps n false n (Nat.le_refl _)
  · exact mid (Or.inr ⟨rfl,rfl⟩)

theorem terminal_pose (n : Nat) (e : Bool) :
    (terminal n e).pos=tip n e ∧ (terminal n e).dir=exitDir e := by
  cases e <;> exact ⟨rfl,rfl⟩

theorem backward (hn : 0<n) (e : Bool) : Cycle (reverseC (launch n e)) 97 := by
  rw [launch,reverseC_involutive]
  apply (centered (d:=.north) (by decide : 97<104) rfl rfl).mpr
  intro p hp
  have h := left_bound hp
  change paper n e 0 p=true ↔ p ∈ inlet
  rw [paper,decide_eq_true_iff]
  constructor
  · rintro (a|a|a)
    · exact a
    · have := stairs_level ((stairs_mem n p).mpr a)
      omega
    · have := far_level a
      omega
  · exact Or.inl

theorem bottom_only {p : Point} (hn : 0<n) (e : Bool)
    (hp : weight p≤ -2*(n:Int)) :
    paper n e n p=true ↔ p ∈ far n e := by
  rw [paper,decide_eq_true_iff]
  constructor
  · rintro (a|a|a)
    · have := near_level a
      omega
    · simp only [Rung,weight] at a hp
      omega
    · exact a
  · exact fun h => Or.inr (Or.inr h)

theorem bottom_live (e : Bool) (n : Nat) (p : Point)
    (ha : live (exitPhase e) (exitDir e) (subPoint p (tip n e))) :
    weight p≤ -2*(n:Int) := by
  have hb := right_bound ha
  cases e <;> simp [tip,white,black,weight,subPoint] at hb ⊢ <;> omega

theorem untouched (e : Bool) (n : Nat) (p : Point)
    (ha : live (exitPhase e) (exitDir e) (subPoint p (tip n e))) :
    (terminal n e).board p=paper n e n p := by
  cases e
  · rfl
  · change flip (paper n true n) (white n) p=_
    apply flip_other
    intro h
    subst p
    have he : subPoint (white n) (tip n true)=(1,0) := by
      apply Prod.ext <;> simp [tip,subPoint,white,black] <;> omega
    rw [he] at ha
    exact hole ha

theorem forward (hn : 0<n) (e : Bool) :
    Cycle (run (launch n e) (span n e)) (exitPhase e) := by
  rw [arrives,centered_at (exit_lt e),(terminal_pose n e).1,(terminal_pose n e).2]
  intro p hp
  rw [untouched e n p hp,bottom_only hn e (bottom_live e n p hp),far_mem]
  <;> exact Iff.rfl

theorem wind_forward (hn : 0<n) (e : Bool) :
    HighwayFrom (run (launch n e) (span n e)) 0 104 (2,-2) := by
  have hx : (run (launch n e) (span n e)).dir=exitDir e := by
    rw [arrives,(terminal_pose n e).2]
  have hf := law (exit_lt e) (forward hn e)
  rw [hx,(checks.2.2.2.2.2.1 e).1] at hf
  exact hf

theorem wind_backward (hn : 0<n) (e : Bool) :
    HighwayFrom (reverseC (launch n e)) 0 104 (2,-2) := by
  have hx : (reverseC (launch n e)).dir=.north := by
    rw [launch,reverseC_involutive]
    rfl
  have hb := law (by decide : 97<104) (backward hn e)
  rw [hx,checks.1] at hb
  exact hb

theorem bends (hn : 0<n) (e : Bool) : Bridge (launch n e) (span n e) :=
  ⟨tail_of_cycle (wind_backward hn e) (backward hn e) (by decide),
   tail_of_cycle (wind_forward hn e) (forward hn e) (Nat.le_of_lt (exit_lt e)),
   (2,-2),wind_backward hn e,wind_forward hn e⟩

end LangtonsAnt.Bilateral.Hairpin

/-!
# Every gap of at least three edges, with exact onsets

This direction is constructive and independent of the exclusion of
shorter gaps. In both time directions the physical onset is exactly
the requested edge count, even allowing arbitrary positive periods.
The reverse clock is measured from the reverse of the far endpoint.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost

variable {s : State} {n i T : Nat} {v : Point}

theorem mismatch (hT : 0<T) (hi : 0<i) (hi' : i<104)
    (h : Cycle (run s T) i) (hw : HighwayFrom (run s T) 0 104 v)
    (hm : readColor s (T-1)=(!certifiedColor (i+103))) :
    Physical s T ∧ Canonical s (T+(104-i)) ∧ StandardHighwayFrom s (T+(104-i)) v := by
  have hl : HighwayFrom s T 104 v := by
    intro k hk
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc,run_add s T,run_add s T]
    exact hw u (Nat.zero_le _)
  have hp : Physical s T := by
    refine ⟨⟨104,v,by decide,hl⟩,?_⟩
    intro t q hq w hh
    apply Nat.le_of_not_gt
    intro e
    have ha := (cancel_tail hq hh hl).reads_periodic (n:=T-1) (by omega)
    rw [show T-1+104=T+103 by omega,← read_after,h,hm] at ha
    cases he : certifiedColor (i+103) <;> simp [he] at ha
  have hc : StandardHighwayFrom s (T+(104-i)) v := by
    refine ⟨fun k hk => hl k (by omega),?_⟩
    intro j
    rw [Nat.add_assoc,← read_after,h,standardColor_eq_certifiedColor]
    unfold certifiedColor
    rw [show (i+(104-i+j))%104=j%104 by omega]
  exact ⟨hp,canonical_earliest hp hc (by omega),hc⟩

theorem outgoing (hn : 0<n) (e : Bool) :
    readColor (launch n e) (span n e-1)=(!certifiedColor (exitPhase e+103)) := by
  cases e
  · rw [readColor,show span n false-1=2*(n-1)+2 by simp [span] <;> omega,
      mid (Or.inl (by omega)),read_back false (by omega)]
    change true=(!certifiedColor (67+103))
    rw [checks.2.2.2.2.2.2.2.2.1]
    rfl
  · rw [readColor,show span n true-1=2*n+1 by simp [span] <;> omega,after_steps _ _ _ (by omega)]
    change paper n true n (white n)=(!certifiedColor (70+103))
    rw [pale (Or.inr ⟨rfl,rfl⟩),checks.2.2.2.2.2.2.2.2.2]
    rfl

def returning (s : State) (T : Nat) := reverseC (run s T)

theorem span_pos (n : Nat) (e : Bool) : 0<span n e := by cases e <;> simp [span] <;> omega

theorem incoming_bit (hn : 0<n) (e : Bool) :
    readColor (returning (launch n e) (span n e)) (span n e-1)=(!certifiedColor (97+103)) := by
  have he : readColor (launch n e) 1=false := by
    rw [readColor,show 1=2*0+1 by decide,after_steps _ _ _ (by omega)]
    exact pale (Or.inl hn)
  have h := read_reverseC_run (launch n e) 1 (span n e-1)
  have := span_pos n e
  rw [show 1+(span n e-1)=span n e by omega,he] at h
  rw [checks.2.2.2.2.2.2.2.1]
  exact h

structure ExactBridge (s : State) (T f m : Nat) : Prop where
  finite : FiniteSupport s.board
  mass : ∃ l : List Point, l.Nodup ∧ l.length=m ∧ ∀ p, p ∈ l ↔ s.board p=true
  bridge : Bridge s T
  forward : Physical s T ∧ Canonical s (T+f) ∧ StandardHighwayFrom s (T+f) (2,-2)
  backward : Physical (returning s T) T ∧ Canonical (returning s T) (T+7) ∧
    StandardHighwayFrom (returning s T) (T+7) (2,-2)

theorem family (hn : 0<n) (e : Bool) :
    ExactBridge (launch n e) (span n e) (104-exitPhase e) (amount n e) := by
  have hl : 0<exitPhase e := by cases e <;> decide
  refine ⟨finite n e,⟨marks n e,marks_clean n e,marks_length n e,marks_exact n e⟩,
    bends hn e,mismatch (span_pos n e) hl (exit_lt e) (forward hn e) (wind_forward hn e)
      (outgoing hn e),?_⟩
  have hm : run (returning (launch n e) (span n e)) (span n e)=reverseC (launch n e) := by
    simpa only [Nat.zero_add,run_zero,returning] using run_reverseC_run (launch n e) 0 (span n e)
  exact mismatch (s:=returning (launch n e) (span n e)) (i:=97) (v:=(2,-2))
    (span_pos n e) (by decide) (by decide)
    (by rw [hm];exact backward hn e) (by rw [hm];exact wind_backward hn e) (incoming_bit hn e)

/-- The prescribed delay, not just a lower bound on the transient. -/
theorem all_long (T : Nat) (h : 3≤T) :
    ∃ s : State, ExactBridge s T (if T%2=0 then 34 else 37)
      ((T-1)/2+(if T%2=0 then 32 else 33)) := by
  let n := (T-1)/2
  have hn : 0<n := by unfold n;omega
  by_cases hp : T%2=0
  · have he : span n true=T := by simp [span,n] <;> omega
    have hh := family hn true
    rw [he] at hh
    rw [ite_eq_left hp,ite_eq_left hp]
    exact ⟨_,hh⟩
  · have he : span n false=T := by simp [span,n] <;> omega
    have hh := family hn false
    rw [he] at hh
    rw [ite_eq_right hp,ite_eq_right hp]
    exact ⟨_,hh⟩

end LangtonsAnt.Bilateral.Hairpin
