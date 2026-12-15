import HairpinScreen

/-! ### HairpinPlane -/
/-!
# A single transverse coordinate frame for a pair of standard tails

The map q sends the standard displacement (-2,-2) to the common
outward displacement. Apply its inverse to absolute positions and
take y-x. In this frame every standard tail uses precisely eleven
consecutive levels, and visits each of them cofinally.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Plane
open TimeReversal Onset Onset.Cost Plate

def drift (q : Direction) := rotatePoint q (-2,-2)
def measure (q : Direction) (p : Point) :=
  let u := rotatePoint (inverseRotation q) p
  u.2-u.1
def rank (i : Nat) := (dial i).2-(dial i).1+8
def cross (q : Direction) : Int := if q.horizontal then 1 else 0

structure Strip (s : State) (q : Direction) (L : Int) : Prop where
  bounded : ∀ k, L≤measure q (run s k).pos ∧ measure q (run s k).pos≤L+10
  returns : ∀ a : Fin 11, ∀ N : Nat, ∃ k, N≤k ∧ measure q (run s k).pos=L+a.val

structure Frame (s : State) (q : Direction) (L : Int) : Prop where
  tail : Tail s
  law : HighwayFrom s 0 104 (drift q)
  strip : Strip s q L

structure Joined (s : State) (T : Nat) (q : Direction) (L R : Int) : Prop where
  left : Frame (reverseC s) q L
  right : Frame (run s T) q R

variable {s : State} {n i T : Nat} {q d : Direction} {L R : Int}

theorem drift_inj (h : drift q=drift d) : q=d := by
  cases q <;> cases d <;> first | rfl | (revert h;decide)

theorem Strip.unique (h : Strip s q L) (g : Strip s q R) : L=R := by
  obtain ⟨k,_,a⟩ := h.returns 0 0
  obtain ⟨l,_,b⟩ := g.returns 0 0
  have hx := (g.bounded k).1
  have hy := (h.bounded l).1
  change measure q (run s k).pos=L+0 at a
  change measure q (run s l).pos=R+0 at b
  omega

theorem Strip.later (h : Strip s q L) : Strip (step s) q L := by
  constructor
  · intro k
    rw [step_run]
    exact h.bounded _
  · intro a N
    obtain ⟨k,hk,he⟩ := h.returns a (N+1)
    exact ⟨k-1,by omega,by rwa [step_run,show k-1+1=k by omega]⟩

theorem Frame.unique (h : Frame s q L) (g : Frame s d R) : q=d ∧ L=R := by
  have hd := drift_inj (unique_wind h.law g.law)
  subst d
  exact ⟨rfl,h.strip.unique g.strip⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem digits :
    (∀ t : Fin 104, 0≤rank t.val ∧ rank t.val≤10 ∧
      ∀ d ∈ [Direction.north,.east,.south,.west], (rank t.val+cross d+cross (orient t.val d))%2=0) ∧
    (∀ a : Fin 11, ∃ t : Fin 104, rank t.val=a.val) ∧
    (∀ g ∈ delays, 1≤rank (104-g) ∧ rank (104-g)≤9) := by
  decide +kernel

theorem calibrated (hi : i<104) (h : Cycle s i) (k : Nat) :
    measure (orient i s.dir) (run s k).pos=
      measure (orient i s.dir) s.pos-rank i+rank ((i+k)%104) := by
  let d := orient i s.dir
  let p := subPoint s.pos (rotatePoint d (dial i))
  let y := pose d p (run guide i)
  have hx : s.pos=y.pos := by
    change s.pos=addPoint p (rotatePoint d (run guide i).pos)
    rw [dial_eq hi]
    apply Prod.ext <;> simp only [p,addPoint,subPoint] <;> omega
  have hy : s.dir=y.dir := by
    change s.dir=rotateDir d (run guide i).dir
    rw [show (run guide i).dir=facing i from facing_check ⟨i,hi⟩]
    exact (orient_correct i s.dir).symm
  have hc : Cycle (run guide i) i := by
    intro j
    rw [read_after]
    exact highwaySeed_exact_reads _
  have he := (h.same_pose (hc.pose_cycle d p) hx hy k).1
  rw [he,pose_run,← run_add]
  change measure d (addPoint p (rotatePoint d (run guide (i+k)).pos))=measure d s.pos-rank i+rank ((i+k)%104)
  rw [point_eq]
  unfold p
  generalize i+k=t
  cases d <;> simp only [measure,rank,rotatePoint,inverseRotation,addPoint,subPoint,
    point,dial,place] <;> omega

theorem strip (hi : i<104) (h : Cycle s i) :
    Strip s (orient i s.dir) (measure (orient i s.dir) s.pos-rank i) := by
  constructor
  · intro k
    rw [calibrated hi h]
    obtain ⟨a,b,_⟩ := digits.1 ⟨(i+k)%104,by omega⟩
    change 0≤rank ((i+k)%104) at a
    change rank ((i+k)%104)≤10 at b
    omega
  · intro a N
    obtain ⟨t,ht⟩ := digits.2.1 a
    let k := (N+1)*104+t.val-i
    refine ⟨k,by unfold k;omega,?_⟩
    rw [calibrated hi h,show (i+k)%104=t.val by unfold k;omega,ht]

theorem frame (hi : i<104) (h : Cycle s i) :
    Frame s (orient i s.dir) (measure (orient i s.dir) s.pos-rank i) :=
  ⟨h.tail hi,LangtonsAnt.Bilateral.law hi h,strip hi h⟩

theorem frame_exists (h : Tail s) :
    ∃ q L, Frame s q L := by
  obtain ⟨i,hi⟩ := cycle_of_tail h
  exact ⟨_,_,frame (by omega : i%104<104) hi.short⟩

theorem Frame.extend (h : Frame (step s) q L) (g : Tail s) : Frame s q L := by
  obtain ⟨d,H,e⟩ := frame_exists g
  have he := inherited g h.law
  have hd := drift_inj (unique_wind e.law he)
  subst d
  have hx := e.strip.later.unique h.strip
  rwa [← hx]

theorem Frame.axis (h : Frame s q L) : (L+cross q)%2=axisParity s := by
  obtain ⟨t,ht⟩ := cycle_of_tail h.tail
  let i := t%104
  have hi : i<104 := by unfold i;omega
  obtain ⟨e,f⟩ := h.unique (frame hi ht.short)
  have ha : (rank i+cross s.dir+cross (orient i s.dir))%2=0 :=
    (digits.1 ⟨i,hi⟩).2.2 s.dir (by cases s.dir <;> decide)
  rw [e,f]
  generalize orient i s.dir=d at ha ⊢
  unfold axisParity
  change _=(weight s.pos+cross s.dir)%2
  cases d <;> simp only [measure,weight,rotatePoint,inverseRotation] <;> omega

theorem Joined.odd (h : Joined s T q L R) : (R-L)%2=1 := by
  have a := h.left.axis
  have b := h.right.axis
  rw [axisParity_run] at b
  have := reverseC_axis_ne s
  omega

theorem Joined.bridge (h : Joined s T q L R) : Bridge s T :=
  ⟨h.left.tail,h.right.tail,_,h.left.law,h.right.law⟩

theorem join (h : Bridge s T) : ∃ q L R, Joined s T q L R := by
  obtain ⟨a,b,v,ha,hb⟩ := h
  obtain ⟨q,L,h₁⟩ := frame_exists a
  obtain ⟨d,R,h₂⟩ := frame_exists b
  have hd := drift_inj ((unique_wind h₂.law hb).trans (unique_wind ha h₁.law))
  subst d
  exact ⟨q,L,R,h₁,h₂⟩

end LangtonsAnt.Bilateral.Hairpin.Plane

/-! ### HairpinTrim -/
/-!
# Removing padding without changing either strip

If the next state inward still has the outward highway, its
predecessor law agrees with the same period-104 displacement.
Each strip has a unique cofinal minimum; advancing or deleting
one step therefore cannot change the absolute transverse levels.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Plane
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {n T a b t : Nat} {q : Direction} {L R : Int}

theorem before_clock (h : Physical (run s a) t) (ht : 0<t) :
    Physical s (a+t) := by
  obtain ⟨P,v,hP,hv⟩ := h.1
  constructor
  · refine ⟨P,v,hP,?_⟩
    intro k hk
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤k)
    rw [Nat.add_assoc,run_add s a,run_add s a]
    exact hv _ (by omega)
  · intro k P hP v hv
    have hh : HighwayFrom (run s a) (k-a) P v := by
      intro j hj
      rw [← run_add,← run_add,← Nat.add_assoc]
      exact hv _ (by omega)
    have := h.2 (k-a) P hP v hh
    omega

theorem pivot (h : Frame (run s (n+1)) q R) (hn : ¬Tail (run s n)) :
    Physical s (n+1) ∧ R+1≤measure q (run s (n+1)).pos ∧
      measure q (run s (n+1)).pos≤R+9 := by
  have hh := h.tail
  rw [run_succ] at hh
  obtain ⟨g,hg,hp,_,hc⟩ := critical hn hh
  rw [← run_succ] at hc
  have hi : 104-g<104 := by have := range_check _ hg;omega
  obtain ⟨e,f⟩ := h.unique (frame hi hc)
  have hd := digits.2.2 g hg
  refine ⟨before_clock hp (by decide),?_⟩
  rw [e,f]
  omega

structure Core (s : State) (T : Nat) (q : Direction) (L R : Int) : Prop where
  joined : Joined s T q L R
  forward : Physical s T
  backward : Physical (returning s T) T
  left : L+1≤measure q s.pos ∧ measure q s.pos≤L+9
  right : R+1≤measure q (run s T).pos ∧ measure q (run s T).pos≤R+9

theorem Joined.shutdown (h : Joined s (n+1) q L R)
    (ha : ¬Tail (reverseC (step s))) (hb : ¬Tail (run s n)) :
    Core s (n+1) q L R := by
  obtain ⟨hp,hr⟩ := pivot h.right hb
  have he : Frame (run (returning s (n+1)) (n+1)) q L := by
    rw [returning,reverse_after]
    exact h.left
  have hx : ¬Tail (run (returning s (n+1)) n) := by
    rw [returning,show n+1=1+n by omega,run_reverseC_run]
    exact ha
  obtain ⟨hq,hl⟩ := pivot he hx
  rw [returning,reverse_after] at hl
  exact ⟨h,hp,hq,hl,hr⟩

theorem Joined.drop_left (h : Joined s (n+1) q L R)
    (ha : Tail (reverseC (step s))) : Joined (step s) n q L R := by
  constructor
  · have hx : Frame (step (reverseC (step s))) q L := by
      rw [step_reverseC_step]
      exact h.left
    exact hx.extend ha
  · rw [step_run]
    exact h.right

theorem Joined.drop_right (h : Joined s (n+1) q L R)
    (hb : Tail (run s n)) : Joined s n q L R := by
  have ht := h.right
  rw [run_succ] at ht
  exact ⟨h.left,ht.extend hb⟩

theorem trim (h : Joined s T q L R) :
    ∃ a b t, a+t+b=T ∧ Core (run s a) t q L R := by
  induction T generalizing s with
  | zero => exact (Hairpin.zero s h.bridge).elim
  | succ n ih =>
    by_cases ha : Tail (reverseC (step s))
    · obtain ⟨a,b,t,e,g⟩ := ih (h.drop_left ha)
      rw [step_run] at g
      exact ⟨a+1,b,t,by omega,g⟩
    by_cases hb : Tail (run s n)
    · obtain ⟨a,b,t,e,g⟩ := ih (h.drop_right hb)
      exact ⟨a,b+1,t,by omega,g⟩
    exact ⟨0,0,n+1,by omega,h.shutdown ha hb⟩

theorem clocks (he : a+t+b=T) (h : Core (run s a) t q L R) :
    Physical s (a+t) ∧ Physical (returning s T) (b+t) := by
  have ht := at_least_three h.joined.bridge
  have hb : Physical (run (returning s T) b) t := by
    rw [← he,returning,run_reverseC_run,run_add s a]
    exact h.backward
  exact ⟨before_clock h.forward (by omega),before_clock hb (by omega)⟩

theorem physical_unique (h : Physical s a) (g : Physical s b) : a=b := by
  obtain ⟨P,v,hP,hv⟩ := h.1
  obtain ⟨Q,w,hQ,hw⟩ := g.1
  exact Nat.le_antisymm (h.2 b Q hQ w hw) (g.2 a P hP v hv)

theorem exact_core (h : Joined s T q L R) (hf : Physical s a)
    (hb : Physical (returning s T) b) :
    a≤T ∧ b≤T ∧ T+3≤a+b ∧ Core (run s (T-b)) (a+b-T) q L R := by
  obtain ⟨u,v,t,he,hc⟩ := trim h
  obtain ⟨ha,hb'⟩ := clocks he hc
  have a' := physical_unique hf ha
  have b' := physical_unique hb hb'
  have := at_least_three hc.joined.bridge
  refine ⟨by omega,by omega,by omega,?_⟩
  rwa [show T-b=u by omega,show a+b-T=t by omega]

end LangtonsAnt.Bilateral.Hairpin.Plane

/-! ### HairpinSeparation -/
/-!
# Sharp transverse separation and rigidity after trimming

No distance hypothesis is imposed. At maximum separation, the
trimmed core is geodesic. For even lengths one edge of padding can
remain because consecutive odd and even lengths have the same cap.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Plane
open TimeReversal Onset Onset.Cost Plate

def tax (p r : Point) := (r.1-p.1).natAbs+(r.2-p.2).natAbs
def top (t : Nat) := t+7+t%2

variable {s : State} {n T a b t : Nat} {q : Direction} {L R : Int}

theorem walk (s : State) (T : Nat) :
    tax s.pos (run s T).pos≤T ∧ tax s.pos (run s T).pos%2=T%2 := by
  induction T with
  | zero => simp [tax]
  | succ T ih =>
    rw [run_succ]
    change tax s.pos (move (run s T).pos (turn _ _))≤T+1 ∧
      tax s.pos (move (run s T).pos (turn _ _))%2=(T+1)%2
    unfold tax at ih ⊢
    cases turn ((run s T).board (run s T).pos) (run s T).dir <;> simp only [move] <;> omega

theorem lipschitz (q : Direction) (p r : Point) :
    (measure q r-measure q p).natAbs≤tax p r := by
  cases q <;> simp only [tax,measure,inverseRotation,rotatePoint] <;> omega

theorem Core.slack (h : Core s t q L R) :
    (R-L).natAbs≤tax s.pos (run s t).pos+8 := by
  have hl := h.left
  have hr := h.right
  have hm := lipschitz q s.pos (run s t).pos
  omega

theorem Core.cap (h : Core s t q L R) : (R-L).natAbs≤top t := by
  have hx := h.slack
  have ht := walk s t
  have ho := h.joined.odd
  unfold top
  omega

theorem Core.straight (h : Core s t q L R) (e : t+7≤(R-L).natAbs) :
    tax s.pos (run s t).pos=t := by
  have hx := h.slack
  have ht := walk s t
  omega

theorem clock_price (h : Joined s T q L R) (hf : Physical s a)
    (hb : Physical (returning s T) b) :
    T+3≤a+b ∧ (R-L).natAbs≤top (a+b-T) ∧
    (R-L).natAbs≤tax (run s (T-b)).pos (run s a).pos+8 := by
  obtain ⟨ha,hb',ht,hc⟩ := exact_core h hf hb
  have hu := hc.slack
  rw [← run_add,show T-b+(a+b-T)=a by omega] at hu
  exact ⟨ht,hc.cap,hu⟩

theorem bounds (h : Joined s T q L R) :
    (R-L)%2=1 ∧ 1≤(R-L).natAbs ∧ (R-L).natAbs≤top T := by
  obtain ⟨a,b,t,he,hc⟩ := trim h
  have ht := hc.cap
  have ho := h.odd
  unfold top at ht ⊢
  omega

theorem rigidity (h : Joined s T q L R) (hx : (R-L).natAbs=top T) :
    ∃ a b t, a+t+b=T ∧ a+b+T%2≤1 ∧
      Core (run s a) t q L R ∧ (R-L).natAbs=top t ∧
      tax (run s a).pos (run s (a+t)).pos=t ∧
      Physical s (a+t) ∧ Physical (returning s T) (b+t) := by
  obtain ⟨a,b,t,he,hc⟩ := trim h
  have ht := hc.cap
  have hp := clocks he hc
  have hs := hc.straight (by unfold top at hx;omega)
  rw [← run_add] at hs
  unfold top at ht hx
  exact ⟨a,b,t,he,by omega,hc,by unfold top;omega,hs,hp⟩

theorem odd_equality (h : Joined s T q L R) (he : (R-L).natAbs=T+8) :
    T%2=1 ∧ tax s.pos (run s T).pos=T ∧ Physical s T ∧ Physical (returning s T) T := by
  have ht := (bounds h).2.2
  unfold top at ht
  obtain ⟨a,b,t,hh,ha,_,_,hg,hf,hb⟩ := rigidity h (by unfold top;omega)
  have e : a=0 := by omega
  have f : b=0 := by omega
  subst a b
  rw [show t=T by omega] at hg hf hb
  simpa only [Nat.zero_add,run_zero] using
    (show T%2=1 ∧ tax (run s 0).pos (run s (0+T)).pos=T ∧ Physical s (0+T) ∧
      Physical (returning s T) (0+T) from ⟨by omega,hg,hf,hb⟩)

theorem strips (h : Bridge s T) :
    ∃ q L R, Joined s T q L R ∧ (R-L)%2=1 ∧
      1≤(R-L).natAbs ∧ (R-L).natAbs≤top T := by
  obtain ⟨q,L,R,hj⟩ := join h
  exact ⟨q,L,R,hj,bounds hj⟩

end LangtonsAnt.Bilateral.Hairpin.Plane

/-! ### HairpinAttain -/
/-!
# Sharpness with independently prescribed physical clocks

The explicit finite staircase realizes the upper bound. Padding
independently on either side realizes every admissible pair of
physical clocks at the sharp separation for those clocks.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Plane
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {n T a b t : Nat} {q : Direction} {L R : Int}

theorem Strip.future (h : Strip s q L) (k : Nat) : Strip (run s k) q L := by
  induction k with
  | zero => exact h
  | succ k ih => rw [run_succ];exact ih.later

theorem Frame.future (h : Frame s q L) (k : Nat) : Frame (run s k) q L := by
  obtain ⟨i,hi⟩ := cycle_of_tail h.tail
  have hc : Cycle (run s k) (i+k) := by
    intro j
    rw [read_after,Nat.add_assoc]
    exact hi _
  refine ⟨hc.short.tail (by omega),?_,h.strip.future k⟩
  intro j _
  simpa only [← run_add,← Nat.add_assoc] using h.law (k+j) (Nat.zero_le _)

structure Witness (s : State) (T : Nat) (q : Direction) (L R : Int) (a b : Nat) : Prop where
  finite : FiniteSupport s.board
  joined : Joined s T q L R
  forward : Physical s a
  backward : Physical (returning s T) b

theorem turn_twice (s : State) (T : Nat) : returning (returning s T) T=s := by
  rw [returning,returning,reverse_after,reverseC_involutive]

theorem Witness.mirror (h : Witness s T q L R a b) :
    Witness (returning s T) T q R L b a := by
  refine ⟨reverseC_finiteSupport (finiteSupport_run s h.finite T),⟨?_,?_⟩,h.backward,?_⟩
  · rw [returning,reverseC_involutive]
    exact h.joined.right
  · rw [returning,reverse_after]
    exact h.joined.left
  · rw [turn_twice]
    exact h.forward

theorem Witness.after (h : Witness s T q L R a b) (k : Nat) :
    Witness s (T+k) q L R a (b+k) := by
  refine ⟨h.finite,⟨h.joined.left,?_⟩,h.forward,?_⟩
  · rw [run_add]
    exact h.joined.right.future k
  · obtain ⟨ha,_,hc,_⟩ := exact_core h.joined h.forward h.backward
    have hx : Physical (run (returning s (T+k)) k) b := by
      rw [returning,run_reverseC_run]
      exact h.backward
    rw [Nat.add_comm b k]
    exact before_clock hx (by omega)

theorem Witness.pad (h : Witness s T q L R a b) (u v : Nat) :
    ∃ r, Witness r (T+u+v) q L R (a+u) (b+v) :=
  ⟨_,((h.mirror.after u).mirror.after v)⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem launch_coordinates :
    orient 97 .north=.west ∧ rank 97=9 ∧
      ∀ e : Bool, orient (exitPhase e) (exitDir e)=.west ∧
        rank (exitPhase e)=(if e then 2 else 1) := by
  decide +kernel

theorem launch_witness (hn : 0<n) (e : Bool) :
    Witness (launch n e) (span n e) .west (-9) ((top (span n e):Int)-9)
      (span n e) (span n e) := by
  have h := family hn e
  refine ⟨h.finite,⟨?_,?_⟩,h.forward.1,h.backward.1⟩
  · have hx := frame (by decide : 97<104) (backward hn e)
    rw [launch,reverseC_involutive] at hx ⊢
    change Frame _ (orient 97 .north) (measure (orient 97 .north) (0,0)-rank 97) at hx
    rw [launch_coordinates.1,launch_coordinates.2.1] at hx
    exact hx
  · have hx := frame (exit_lt e) (forward hn e)
    rw [arrives,(terminal_pose n e).1,(terminal_pose n e).2,
      (launch_coordinates.2.2 e).1,(launch_coordinates.2.2 e).2] at hx
    have he : measure .west (tip n e)-(if e then 2 else 1)=((top (span n e):Int)-9) := by
      cases e <;> simp [tip,white,black,span,measure,top,inverseRotation,rotatePoint] <;> omega
    rw [he] at hx
    rw [arrives]
    exact hx

theorem peak (hT : 3≤T) : ∃ s, Witness s T .west (-9) ((top T:Int)-9) T T := by
  let n := (T-1)/2
  have hn : 0<n := by unfold n;omega
  by_cases hp : T%2=0
  · have he : span n true=T := by simp [span,n] <;> omega
    have hh := launch_witness hn true
    rw [he] at hh
    exact ⟨_,hh⟩
  · have he : span n false=T := by simp [span,n] <;> omega
    have hh := launch_witness hn false
    rw [he] at hh
    exact ⟨_,hh⟩

/-- Necessary and sufficient clock constraints; the maximum is attained. -/
theorem prescribed_peak :
    (∃ s, Witness s T .west (-9) ((top (a+b-T):Int)-9) a b) ↔
      a≤T ∧ b≤T ∧ T+3≤a+b := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨ha,hb,ht,_⟩ := exact_core h.joined h.forward h.backward
    exact ⟨ha,hb,ht⟩
  · rintro ⟨ha,hb,ht⟩
    obtain ⟨s,h⟩ := peak (by omega : 3≤a+b-T)
    obtain ⟨r,g⟩ := h.pad (T-b) (T-a)
    rw [show a+b-T+(T-b)+(T-a)=T by omega,show a+b-T+(T-b)=a by omega,
      show a+b-T+(T-a)=b by omega] at g
    exact ⟨r,g⟩

/-- The existence of any two outward standard tails with the prescribed
clocks already implies a finite witness at the largest possible gap. -/
theorem optimal (h : Bridge s T) (hf : Physical s a) (hb : Physical (returning s T) b) :
    ∃ r, Witness r T .west (-9) ((top (a+b-T):Int)-9) a b := by
  obtain ⟨d,l,u,hj⟩ := join h
  obtain ⟨ha,hb',ht,_⟩ := exact_core hj hf hb
  exact prescribed_peak.mpr ⟨ha,hb',ht⟩

/-- Away from separations smaller than 11 the absolute-gap spectrum
has no additional holes. No clock assumptions in this statement. -/
theorem large_gap {D : Nat} (hD : 11≤D) :
    (∃ (s : State) (q : Direction) (L R : Int), FiniteSupport s.board ∧ Joined s T q L R ∧ (R-L).natAbs=D) ↔
      D%2=1 ∧ D≤top T := by
  constructor
  · rintro ⟨s,d,L,R,_,h,e⟩
    obtain ⟨ho,_,ht⟩ := bounds h
    omega
  · rintro ⟨ho,ht⟩
    have he : top (D-8)=D := by unfold top;omega
    have hh : D-8≤T := by unfold top at ht;omega
    obtain ⟨s,h⟩ := peak (by omega : 3≤D-8)
    have g := h.after (T-(D-8))
    rw [show D-8+(T-(D-8))=T by omega,he] at g
    exact ⟨_,_,_,_,g.finite,g.joined,by omega⟩

end LangtonsAnt.Bilateral.Hairpin.Plane
