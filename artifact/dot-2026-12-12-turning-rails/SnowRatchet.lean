import SnowPlay
import SnowGlaze

set_option format.width 180

/-!
# A moving square frame and fresh-stroke constructor

We only need the forward image of past queries. No inverse
or injectivity hypothesis on a frame is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet

structure Frame where
  pos : Point → Point
  dir : Direction → Direction
  takes : ∀ z d, pos (move z d)=move (pos z) (dir d)
  faces : ∀ c d, dir (turn c d)=turn c (dir d)

def lower (z : Point) : Point := (z.1,z.2-2)
def swing (z : Point) : Point := (3-z.2,z.1)

def origin : Frame where
  pos z := (z.1,z.2-1)
  dir d := d
  takes := by
    intro z d
    cases d <;> simp [move] <;> omega
  faces := by intros; rfl

def Frame.next (f : Frame) : Frame where
  pos z := lower (f.pos z)
  dir := f.dir
  takes := by
    intro z d
    rw [f.takes]
    cases f.dir d <;> simp [lower,move] <;> omega
  faces := f.faces

def Frame.corner (f : Frame) : Frame where
  pos z := swing (f.pos z)
  dir d := (f.dir d).left
  takes := by
    intro z d
    rw [f.takes]
    cases f.dir d <;> simp [swing,move,Direction.left] <;> omega
  faces := by
    intro c d
    rw [f.faces]
    cases c <;> cases f.dir d <;> rfl

def At (r : Play) (f : Frame) (p : Point) (d : Direction) : Prop :=
  f.pos r.head.pos=p ∧ f.dir r.head.dir=d

def marks : List Bool → Nat
  | [] => 0
  | c::cs => coin c+marks cs

def sites (p : Point) (d : Direction) : List Bool → List Point
  | [] => []
  | c::cs => p::sites (move p (turn c d)) (turn c d) cs

def last (p : Point) (d : Direction) : List Bool → Point × Direction
  | [] => (p,d)
  | c::cs => last (move p (turn c d)) (turn c d) cs

variable {r u : Play} {f : Frame} {p : Point} {d : Direction}
  {a b : Nat} {c : Bool} {cs xs : List Bool}

theorem At.step (h : At r f p d) (hg : Next r u c a b) :
    At u f (move p (turn c d)) (turn c d) := by
  unfold At
  rw [hg.turn_pos,hg.turn_dir,f.takes,f.faces,h.1,h.2]
  exact ⟨rfl,rfl⟩

structure Stroke (r u : Play) (f : Frame) (p : Point) (d : Direction)
    (xs cs : List Bool) : Prop where
  time : u.n=r.n+cs.length
  bill : u.cost=r.cost+marks cs
  gain : u.size=r.size+cs.length
  pose : At u f (last p d cs).1 (last p d cs).2
  tail : u.ends (xs++cs)
  seen : ∀ z, u.hit z → r.hit z ∨ f.pos z∈sites p d cs

theorem stroke (h : At r f p d) (hx : r.ends xs)
    (ha : ∀ z, r.hit z → f.pos z∉sites p d cs) (hd : (sites p d cs).Nodup) :
    ∃ u, Stroke r u f p d xs cs := by
  induction cs generalizing r p d xs with
  | nil =>
    exact ⟨r,rfl,rfl,rfl,h,by simpa using hx,fun _ hz => .inl hz⟩
  | cons c cs ih =>
    rw [sites,List.nodup_cons] at hd
    have hn : ¬r.hit r.head.pos := by
      intro hr
      apply ha _ hr
      rw [sites,h.1]
      exact List.mem_cons_self
    obtain ⟨t,ht⟩ := Play.push hn c
    have hv (z : Point) (hz : t.hit z) : f.pos z∉sites (move p (turn c d)) (turn c d) cs := by
      rcases ht.seen z hz with he|he
      · exact fun hh => ha _ he (List.mem_cons_of_mem _ hh)
      · rw [he,h.1]
        exact hd.1
    obtain ⟨u,hu⟩ := ih (h.step ht) (ht.recorded _ hx) hv hd.2
    refine ⟨u,?_,?_,?_,hu.pose,?_,?_⟩
    · rw [hu.time,ht.time,List.length_cons]
      omega
    · rw [hu.bill,ht.bill,marks,Nat.add_assoc]
    · rw [hu.gain,ht.gain,List.length_cons]
      omega
    · simpa only [List.append_assoc,List.singleton_append] using hu.tail
    · intro z hz
      rw [sites,List.mem_cons]
      rcases hu.seen z hz with he|he
      · rcases ht.seen z he with ht|ht
        · exact .inl ht
        · exact .inr (.inl (by rw [ht,h.1]))
      · exact .inr (.inr he)

#print axioms At.step
#print axioms stroke
end LangtonsAnt.Oblique.Clock.Snow.Ratchet

/-!
# The two physical joints

Write D,F for the coordinates in the current frame. The incoming
heading is west. The first two return readings are forced by the
previous four bits. All remaining sites of either joint lie outside
the allowed old footprint.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet

def cue := [true,false,false,false]

def Allowed (z : Point) : Prop :=
  1<z.1 ∨ (z.2≤1 ∧ (z.2=1 → 0≤z.1))

def Box (a b c : Nat) (z : Point) : Prop :=
  -1≤z.1 ∧ z.1≤(a:Int)+1 ∧ -(b:Int)-2≤z.2 ∧ z.2≤(c:Int)+1

def Band (r : Play) (f : Frame) (a b c : Nat) : Prop :=
  ∀ z, r.hit z → Box a b c (f.pos z)

structure Ready (r : Play) (f : Frame) (k : Nat) : Prop where
  pose : At r f (0,0) .west
  tail : r.ends cue
  region : ∀ z, r.hit z → Allowed (f.pos z)
  clock : r.n+11*k=8*r.cost+3
  tally : r.size+7*k=6*r.cost+4

def stepSites (cs : List Bool) := sites (-1,1) .west cs
def allSites (cs : List Bool) : List Point := (0,0)::(0,1)::stepSites cs

def Legit (cs : List Bool) : Prop :=
  (stepSites cs).Nodup ∧ (∀ z∈stepSites cs, ¬Allowed z) ∧ cue.isSuffixOf cs=true

structure Joint (r u : Play) (f : Frame) (cs : List Bool) : Prop where
  time : u.n=r.n+2+cs.length
  bill : u.cost=r.cost+marks cs
  gain : u.size=r.size+cs.length
  pose : At u f (last (-1,1) .west cs).1 (last (-1,1) .west cs).2
  tail : u.ends cue
  seen : ∀ z, u.hit z → r.hit z ∨ f.pos z∈allSites cs

variable {r u : Play} {f : Frame} {a b c k : Nat} {cs : List Bool}

theorem Ready.act (h : Ready r f k) (hl : Legit cs) :
    ∃ u, Joint r u f cs := by
  obtain ⟨s,hs⟩ := Play.forced h.tail (by decide)
  change Next r s false 0 0 at hs
  have h₁ : At s f (0,1) .north := h.pose.step hs
  have ht : s.ends [false,false,false,false] :=
    Tail.keep (hs.recorded _ h.tail) (by decide)
  obtain ⟨t,hh⟩ := Play.forced ht (by decide)
  change Next s t true 0 0 at hh
  have h₂ : At t f (-1,1) .west := h₁.step hh
  have old (z : Point) (hz : t.hit z) :
      r.hit z ∨ f.pos z=(0,0) ∨ f.pos z=(0,1) := by
    rcases hh.seen _ hz with hs'|he
    · rcases hs.seen _ hs' with hr|he
      · exact .inl hr
      · exact .inr (.inl (by rw [he,h.pose.1]))
    · exact .inr (.inr (by rw [he,h₁.1]))
  have skip (z : Point) (hz : t.hit z) : f.pos z∉stepSites cs := by
    intro hm
    apply hl.2.1 _ hm
    rcases old _ hz with hr|he|he
    · exact h.region _ hr
    · rw [he];unfold Allowed;decide
    · rw [he];unfold Allowed;decide
  have empty : t.ends [] :=
    ⟨t.n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=cs) h₂ empty skip hl.1
  refine ⟨u,?_,?_,?_,hu.pose,Tail.keep hu.tail hl.2.2,?_⟩
  · rw [hu.time,hh.time,hs.time]
  · simp only [hu.bill,hh.bill,hs.bill,Nat.add_zero]
  · simp only [hu.gain,hh.gain,hs.gain,Nat.add_zero]
  · intro z hz
    rw [allSites,List.mem_cons,List.mem_cons]
    rcases hu.seen z hz with hr|he
    · rcases old _ hr with hx|hx|hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr he))

/-- RRLRRR after the shared RL return. -/
def straight := [false,false,true,false,false,false]

/-- RLRRLRRLRRR after the shared RL return. -/
def elbow := [false,true,false,false,true,false,false,true,false,false,false]

set_option maxHeartbeats 1000000 in
theorem straight_ok : Legit straight ∧
    ∀ z∈allSites straight, Allowed (lower z) ∧ Box 0 0 0 (lower z) := by
  unfold Legit Allowed Box
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem elbow_ok : Legit elbow ∧
    ∀ z∈allSites elbow, Allowed (swing z) ∧ Box 4 0 0 (swing z) := by
  unfold Legit Allowed Box
  decide +kernel

theorem Ready.straight_step (h : Ready r f k) :
    ∃ u, Ready u f.next k ∧ u.cost=r.cost+1 ∧
      ∀ a b c, Band r f a b (c+2) → Band u f.next a (b+2) c := by
  obtain ⟨u,hu⟩ := h.act straight_ok.1
  have ht : u.n=r.n+2+6 := hu.time
  have hg : u.size=r.size+6 := hu.gain
  have hb : u.cost=r.cost+1 := hu.bill
  have hp : At u f (0,2) .west := hu.pose
  have hw := h.clock
  have hv := h.tally
  refine ⟨u,⟨?_,hu.tail,?_,by omega,by omega⟩,hb,?_⟩
  · change lower (f.pos u.head.pos)=(0,0) ∧ f.dir u.head.dir=.west
    rw [hp.1,hp.2]
    exact ⟨rfl,rfl⟩
  · intro z hz
    change Allowed (lower (f.pos z))
    rcases hu.seen z hz with he|he
    · have := h.region z he
      unfold Allowed at this ⊢
      unfold lower
      omega
    · exact (straight_ok.2 _ he).1
  · intro a b c ha z hz
    change Box a (b+2) c (lower (f.pos z))
    rcases hu.seen z hz with he|he
    · have := ha z he
      unfold Box at this ⊢
      unfold lower
      omega
    · have := (straight_ok.2 _ he).2
      unfold Box at this ⊢
      omega

theorem Ready.turn_step (h : Ready r f k) (hd : Band r f a b 0) :
    ∃ u, Ready u f.corner (k+1) ∧ u.cost=r.cost+3 ∧ Band u f.corner (b+4) 0 a := by
  obtain ⟨u,hu⟩ := h.act elbow_ok.1
  have ht : u.n=r.n+2+11 := hu.time
  have hg : u.size=r.size+11 := hu.gain
  have hb : u.cost=r.cost+3 := hu.bill
  have hp : At u f (0,3) .north := hu.pose
  have hw := h.clock
  have hv := h.tally
  refine ⟨u,⟨?_,hu.tail,?_,by omega,by omega⟩,hb,?_⟩
  · change swing (f.pos u.head.pos)=(0,0) ∧ (f.dir u.head.dir).left=.west
    rw [hp.1,hp.2]
    exact ⟨rfl,rfl⟩
  · intro z hz
    change Allowed (swing (f.pos z))
    rcases hu.seen z hz with he|he
    · have := hd z he
      unfold Box at this
      unfold Allowed swing
      omega
    · exact (elbow_ok.2 _ he).1
  · intro z hz
    change Box (b+4) 0 a (swing (f.pos z))
    rcases hu.seen z hz with he|he
    · have := hd z he
      unfold Box at this ⊢
      unfold swing
      omega
    · have := (elbow_ok.2 _ he).2
      unfold Box at this ⊢
      omega

#print axioms Ready.act
#print axioms straight_ok
#print axioms elbow_ok
#print axioms Ready.straight_step
#print axioms Ready.turn_step
end LangtonsAnt.Oblique.Clock.Snow.Ratchet

/-!
# Arbitrarily many turns, with explicit mark budgets

After k fully cleared turns, the old visits in the moving frame
fit into the rectangle
  −1 ≤ D ≤ 1 + 4⌊(k+1)/2⌋,   −2 − 4⌊k/2⌋ ≤ F ≤ 1.
Turning exchanges the two long dimensions. Appending exactly
2⌊(k+1)/2⌋ straight blocks then clears the new front F≤1.
The final side can stop without being cleared.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet

def start : Play :=
  ⟨notch,11,by decide,by
    intro p hp
    have he : p=(0,1) := List.mem_singleton.mp hp
    subst p
    exact ⟨7,by decide,rfl⟩⟩

set_option maxHeartbeats 1600000 in
theorem initial : Ready start origin 0 ∧ Band start origin 0 0 0 := by
  have h (i : Fin 11) :
      Allowed (origin.pos (run notch.toState i.val).pos) ∧
      Box 0 0 0 (origin.pos (run notch.toState i.val).pos) := by
    revert i
    unfold Allowed Box
    decide +kernel
  have hx : Tail notch.toState 7 [] :=
    ⟨7,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  refine ⟨⟨⟨rfl,rfl⟩,hx.extend.extend.extend.extend,?_,rfl,?_⟩,?_⟩
  · rintro z ⟨i,hi,rfl⟩
    exact (h ⟨i,hi⟩).1
  · decide +kernel
  · rintro z ⟨i,hi,rfl⟩
    exact (h ⟨i,hi⟩).2

variable {r : Play} {f : Frame} {k B : Nat}

theorem Ready.walk (h : Ready r f k) (m : Nat) :
    ∃ u g, Ready u g k ∧ u.cost=r.cost+m ∧
      ∀ a b c, Band r f a b (c+2*m) → Band u g a (b+2*m) c := by
  induction m with
  | zero => exact ⟨r,f,h,rfl,fun _ _ _ ha => ha⟩
  | succ m ih =>
    obtain ⟨t,g,ht,hc,hd⟩ := ih
    obtain ⟨u,hu,hb,he⟩ := ht.straight_step
    refine ⟨u,g.next,hu,by omega,?_⟩
    intro a b c hr
    rw [show b+2*(m+1)=b+2*m+2 by omega]
    apply he
    apply hd
    rwa [show c+2+2*m=c+2*(m+1) by omega]

def clear (k : Nat) := 2*((k+1)/2)
def spend (k : Nat) := k*k/2
def budget (k : Nat) := 1+3*k+spend (k-1)

theorem price_step (k : Nat) : spend (k+1)=spend k+clear k := by
  have hm : k*k%2=k%2 := by
    rw [Nat.mul_mod]
    have hr : k%2=0 ∨ k%2=1 := by omega
    rcases hr with hr|hr <;> rw [hr] <;> rfl
  unfold spend clear
  rw [Nat.mul_succ (k+1) k,Nat.succ_mul k k]
  omega

theorem cleared (k : Nat) :
    ∃ r f, Ready r f k ∧ r.cost=1+3*k+spend k ∧
      Band r f (4*((k+1)/2)) (4*(k/2)) 0 := by
  induction k with
  | zero => exact ⟨start,origin,initial.1,rfl,initial.2⟩
  | succ k ih =>
    obtain ⟨r,f,hr,hc,hd⟩ := ih
    obtain ⟨t,ht,hb,he⟩ := hr.turn_step hd
    obtain ⟨u,g,hu,hg,ha⟩ := ht.walk (clear k)
    refine ⟨u,g,hu,?_,?_⟩
    · rw [price_step]
      omega
    · have hs := ha (4*(k/2)+4) 0 0
      unfold clear at hs
      rw [show 0+2*(2*((k+1)/2))=4*((k+1)/2) by omega] at hs
      rw [show 4*((k+1+1)/2)=4*(k/2)+4 by omega]
      exact hs he

theorem untucked (k : Nat) : ∃ r f, Ready r f k ∧ r.cost=budget k := by
  cases k with
  | zero => exact ⟨start,origin,initial.1,rfl⟩
  | succ k =>
    obtain ⟨r,f,hr,hc,hd⟩ := cleared k
    obtain ⟨t,ht,hb,_⟩ := hr.turn_step hd
    refine ⟨t,f.corner,ht,?_⟩
    rw [budget,Nat.add_sub_cancel]
    omega

theorem family (hk : budget k≤B) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      ∃ n, n+11*k=8*B+3 ∧ Survey.reach f.toState n+7*k=6*B+4 := by
  obtain ⟨r,f,hr,hc⟩ := untucked k
  obtain ⟨u,_,hu,he,_⟩ := hr.walk (B-budget k)
  have hb : u.cost=B := by omega
  refine ⟨u.seed,u.clean,hb,u.n,?_,?_⟩
  · rw [←hb]
    exact hu.clock
  · rw [←hb]
    exact hu.tally

theorem saturate (hk : budget k≤B) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      ∃ n, n+11*k=8*B+3 ∧ 11*Survey.reach f.toState n=7*n+10*B+23 := by
  obtain ⟨f,hd,hb,n,ht,hv⟩ := family hk
  exact ⟨f,hd,hb,n,ht,by omega⟩

#print axioms initial
#print axioms Ready.walk
#print axioms price_step
#print axioms cleared
#print axioms untucked
#print axioms family
#print axioms saturate
end LangtonsAnt.Oblique.Clock.Snow.Ratchet

/-!
# Discovery prices at the rail coefficient

A straight extension carries no excess at 8p+a=6q. A turn
adds 11p−7q. Thus the upper endpoint 7/11 is exact even if
one allows the intercept to be arbitrarily large.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet
open Survey

variable {p q a b B k : Nat}

def Caps (p q a b : Nat) : Prop :=
  ∀ f : FiniteState, f.black.Nodup → ∀ n, q*reach f.toState n≤p*n+a*f.black.length+b

theorem offset (hk : budget k≤B) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      ∃ n, n+11*k=8*B+3 ∧ 11*reach f.toState n=7*n+10*B+23 ∧
        (∀ g : FiniteState, g.black.length=B → ∀ m,
          11*reach g.toState m+7*n≤11*reach f.toState n+7*m) := by
  obtain ⟨f,hd,hb,n,ht,hv⟩ := saturate hk
  refine ⟨f,hd,hb,n,ht,hv,?_⟩
  intro g hg m
  have := Glaze.endpoint g m
  rw [hg] at this
  split at this <;> omega

theorem cost (h : Caps p q a b) (hk : budget k≤B) :
    6*q*B+4*q+11*p*k≤(8*p+a)*B+3*p+7*q*k+b := by
  obtain ⟨f,hd,hb,n,ht,hv⟩ := family hk
  have hh := h f hd n
  rw [hb] at hh
  have h₁ := congrArg (fun y => p*y) ht
  have h₂ := congrArg (fun y => q*y) hv
  change p*(n+11*k)=p*(8*B+3) at h₁
  change q*(reach f.toState n+7*k)=q*(6*B+4) at h₂
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p 11,Nat.mul_left_comm p 8] at h₁
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 7,Nat.mul_left_comm q 6] at h₂
  rw [Nat.add_mul,Nat.mul_assoc 6,Nat.mul_assoc 11,Nat.mul_assoc 8,Nat.mul_assoc 7]
  omega

theorem strict (h : Caps p q a b) (ha : 8*p+a≤6*q) : 11*p≤7*q := by
  apply Nat.le_of_not_lt
  intro hn
  let k := 3*p+b+1
  have hc := cost h (k:=k) (Nat.le_refl (budget k))
  have h₁ := Nat.mul_le_mul_right (budget k) ha
  have h₂ := Nat.mul_le_mul_right k (show 7*q+1≤11*p by omega)
  rw [Nat.add_mul,Nat.one_mul] at h₂
  unfold k at *
  omega

theorem sharp (hp : 3*q≤5*p) (ha : 8*p+a≤6*q) :
    (∃ b, Caps p q a b) ↔ 8*p+a=6*q ∧ 11*p≤7*q := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨Nat.le_antisymm ha (Glaze.force h).1,strict h ha⟩
  · rintro ⟨he,hq⟩
    exact ⟨10*q,(Glaze.affine hp hq a (10*q)).mpr (by omega)⟩

theorem costs_more (hp : 7*q<11*p) (h : Caps p q a b) :
    6*q<8*p+a := by
  by_cases ha : 8*p+a≤6*q
  · have := strict h ha
    omega
  omega

theorem no_flat : ¬∃ b, Caps 9 14 12 b := by
  rintro ⟨b,h⟩
  exact Nat.not_lt_of_le (by decide : 8*9+12≤6*14) (costs_more (by decide) h)

#print axioms offset
#print axioms cost
#print axioms strict
#print axioms sharp
#print axioms costs_more
#print axioms no_flat
end LangtonsAnt.Oblique.Clock.Snow.Ratchet
