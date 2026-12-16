import HairpinMargin
import HairpinPump

/-!
# A detour in two columns

A rung is entered from below. The ordinary two-turn hairpin reads
the same bit twice and exits downward at the adjacent column. A
longer hairpin uses the opposite bit on its second site, enters a
reflected rung one row up, then reads both toggled sites on return.
This adds four real moves at every level.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

structure Rung where
  a : Point
  left : Bool

namespace Rung

def across (z : Rung) := turn z.left .north
def b (z : Rung) := move z.a z.across
def exit (z : Rung) := move z.b .south
def above (z : Rung) : Rung := ⟨move z.b .north,!z.left⟩

def High (z : Rung) (p : Point) : Prop :=
  z.a.2≤p.2 ∧ (p.1=z.a.1 ∨ p.1=z.b.1)

instance (z : Rung) (p : Point) : Decidable (z.High p) := by
  unfold High
  infer_instance

variable {z : Rung}

theorem geometry (z : Rung) :
    z.b≠z.a ∧ z.above.exit=z.a ∧ z.High z.a ∧ z.High z.b ∧
    ¬z.above.High z.a ∧ ¬z.above.High z.b := by
  obtain ⟨⟨x,y⟩,c⟩ := z
  cases c <;> simp [High,above,b,exit,across,move,turn,Direction.left,Direction.right] <;> omega

theorem climbs (h : z.above.High p) : z.High p := by
  obtain ⟨⟨x,y⟩,c⟩ := z
  cases c <;> simp [High,above,b,across,move,turn,Direction.left,Direction.right] at h ⊢ <;> omega

def EqualOff (z : Rung) (B C : Board) := ∀ p, ¬z.High p → B p=C p

theorem EqualOff.trans (h : z.EqualOff B C) (g : z.EqualOff C F) :
    z.EqualOff B F :=
  fun p hp => (h p hp).trans (g p hp)

theorem EqualOff.widen (h : z.above.EqualOff B C) : z.EqualOff B C :=
  fun p hp => h p (fun he => hp (climbs he))

def Ready (B : Board) : Rung → Nat → Prop
  | z, 0 => B z.a=z.left ∧ B z.b=z.left
  | z, k+1 => B z.a=z.left ∧ B z.b=(!z.left) ∧ Ready B z.above k

theorem transfer (h : Ready B z k) (he : ∀ p, z.High p → B p=C p) :
    Ready C z k := by
  induction k generalizing z with
  | zero =>
    obtain ⟨_,_,ha,hb,_⟩ := z.geometry
    rwa [Ready,← he _ ha,← he _ hb]
  | succ k ih =>
    obtain ⟨_,_,ha,hb,_⟩ := z.geometry
    rw [Ready,← he _ ha,← he _ hb]
    rw [Ready] at h
    exact ⟨h.1,h.2.1,ih h.2.2 (fun p hp => he p (climbs hp))⟩

def tint (z : Rung) (c : Bool) (B : Board) : Board :=
  fun p => if p=z.a then z.left else if p=z.b then c else B p

theorem tint_finite (z : Rung) (c : Bool) (h : FiniteSupport B) :
    FiniteSupport (z.tint c B) := by
  obtain ⟨X,hX⟩ := h
  refine ⟨z.a :: z.b :: X,?_⟩
  intro p hp
  rw [List.mem_cons,List.mem_cons]
  unfold tint at hp
  split at hp
  · exact Or.inl (by assumption)
  split at hp
  · exact Or.inr (Or.inl (by assumption))
  · exact Or.inr (Or.inr (hX _ hp))

theorem tint_clear (z : Rung) (c : Bool) (B : Board) :
    EqualOff z B (z.tint c B) ∧ ∀ p, z.above.High p → B p=z.tint c B p := by
  obtain ⟨_,_,ha,hb,na,nb⟩ := z.geometry
  have ho (p : Point) (xa : p≠z.a) (xb : p≠z.b) : B p=z.tint c B p := by
    simp [tint,xa,xb]
  exact ⟨fun p hp => ho p (fun e => hp (e.symm ▸ ha)) (fun e => hp (e.symm ▸ hb)),
    fun p hp => ho p (fun e => na (e ▸ hp)) (fun e => nb (e ▸ hp))⟩

theorem dye (z : Rung) (k : Nat) (hf : FiniteSupport B) :
    ∃ C, FiniteSupport C ∧ z.EqualOff B C ∧ Ready C z k := by
  induction k generalizing z with
  | zero =>
    refine ⟨_,z.tint_finite z.left hf,(z.tint_clear _ _).1,?_⟩
    simp [Ready,tint,z.geometry.1]
  | succ k ih =>
    obtain ⟨C,hg,hc,hr⟩ := ih z.above
    obtain ⟨hl,hh⟩ := z.tint_clear (!z.left) C
    refine ⟨_,z.tint_finite (!z.left) hg,hc.widen.trans hl,?_⟩
    rw [Ready]
    exact ⟨by simp [tint],by simp [tint,z.geometry.1],transfer hr hh⟩

end Rung
end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Exact exit and unchanged outside board
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

namespace Rung
variable {z : Rung}

def toggle (z : Rung) (B : Board) := flip (flip B z.a) z.b

theorem toggle_clear (z : Rung) (B : Board) :
    z.EqualOff B (z.toggle B) ∧ ∀ p, z.above.High p → B p=z.toggle B p := by
  obtain ⟨_,_,ha,hb,na,nb⟩ := z.geometry
  have ho (p : Point) (xa : p≠z.a) (xb : p≠z.b) : B p=z.toggle B p := by
    rw [toggle,flip_other _ xb,flip_other _ xa]
  exact ⟨fun p hp => ho p (fun e => hp (e.symm ▸ ha)) (fun e => hp (e.symm ▸ hb)),
    fun p hp => ho p (fun e => na (e ▸ hp)) (fun e => nb (e ▸ hp))⟩

theorem pair {d e : Direction} {u v : Bool} (ha : B z.a=u) (hb : B z.b=v)
    (hd : turn u d=z.across) (he : turn v z.across=e) :
    run ⟨B,z.a,d⟩ 2=⟨z.toggle B,move z.b e,e⟩ := by
  have hw : move z.a z.across=z.b := rfl
  change step (step ⟨B,z.a,d⟩)=_
  simp only [step,ha,hd,hw,flip_other _ z.geometry.1,hb,he,toggle]

theorem base {B : Board} (ha : B z.a=z.left) (hb : B z.b=z.left) :
    run ⟨B,z.a,.north⟩ 2=⟨z.toggle B,z.exit,.south⟩ :=
  pair ha hb rfl (by cases z with | mk a c => cases c <;> rfl)

theorem ascend (ha : B z.a=z.left) (hb : B z.b=(!z.left)) :
    run ⟨B,z.a,.north⟩ 2=⟨z.toggle B,z.above.a,.north⟩ :=
  pair (d:=.north) (e:=.north) ha hb rfl (by cases z with | mk a c => cases c <;> rfl)

theorem descend (ha : B z.a=(!z.left)) (hb : B z.b=z.left) :
    run ⟨B,z.a,.south⟩ 2=⟨z.toggle B,z.exit,.south⟩ :=
  pair ha hb (by cases z with | mk a c => cases c <;> rfl)
    (by cases z with | mk a c => cases c <;> rfl)

theorem travel (h : Ready B z k) :
    ∃ C, run ⟨B,z.a,.north⟩ (2+4*k)=⟨C,z.exit,.south⟩ ∧ z.EqualOff B C := by
  induction k generalizing z B with
  | zero =>
    rw [Ready] at h
    exact ⟨_,base h.1 h.2,(z.toggle_clear B).1⟩
  | succ k ih =>
    rw [Ready] at h
    obtain ⟨ha,hb,hr⟩ := h
    obtain ⟨hs,ht⟩ := z.toggle_clear B
    obtain ⟨C,htop,hc⟩ := ih (transfer hr ht)
    obtain ⟨hba,he,_,_,hna,hnb⟩ := z.geometry
    have hca : C z.a=(!z.left) := by
      rw [← hc _ hna,toggle,flip_other _ (Ne.symm hba),flip_same,ha]
    have hcb : C z.b=z.left := by
      rw [← hc _ hnb,toggle,flip_same,flip_other _ hba,hb,Bool.not_not]
    refine ⟨z.toggle C,?_,(hs.trans hc.widen).trans (z.toggle_clear C).1⟩
    rw [show 2+4*(k+1)=2+(2+4*k)+2 by omega,run_add,run_add,
      ascend ha hb,htop,he,descend hca hcb]

end Rung
end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Unchanged observations outside the two marked columns
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

variable {z : Rung}

structure Sync (z : Rung) (s r : State) : Prop where
  pos : s.pos=r.pos
  dir : s.dir=r.dir
  board : z.EqualOff s.board r.board

theorem Sync.flip (h : Sync z s r) :
    z.EqualOff (flip s.board s.pos) (flip r.board r.pos) := by
  intro p hp
  rw [h.pos]
  by_cases he : p=r.pos
  · subst p
    rw [flip_same,flip_same,h.board _ hp]
  · rw [flip_other _ he,flip_other _ he,h.board _ hp]

theorem Sync.color (h : Sync z s r) (hp : ¬z.High s.pos) :
    s.board s.pos=r.board r.pos := by
  rw [h.board _ hp,h.pos]

theorem Sync.step (h : Sync z s r) (hp : ¬z.High s.pos) :
    Sync z (step s) (step r) := by
  refine ⟨?_,?_,h.flip⟩
  · change move s.pos (turn (s.board s.pos) s.dir)=move r.pos (turn (r.board r.pos) r.dir)
    rw [h.color hp,h.pos,h.dir]
  · simp only [LangtonsAnt.step,h.color hp,h.dir]

theorem Sync.reverse (h : Sync z s r) (hp : ¬z.High s.pos) :
    Sync z (reverseC s) (reverseC r) := by
  refine ⟨h.pos,?_,h.flip⟩
  simp only [reverseC,h.color hp,h.dir]

def Avoids (z : Rung) (s : State) (m : Nat) :=
  ∀ i<m, ¬z.High (run s i).pos

theorem Avoids.less (h : Avoids z s m) (he : n≤m) : Avoids z s n :=
  fun i hi => h i (by omega)

theorem Sync.follow (h : Sync z s r) (ha : Avoids z s n) :
    Sync z (run s n) (run r n) ∧ ∀ p, z.High p → r.board p=(run r n).board p := by
  induction n with
  | zero => exact ⟨h,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hs,hc⟩ := ih (ha.less (by omega))
    have hm := ha n (Nat.lt_succ_self _)
    rw [run_succ,run_succ]
    refine ⟨hs.step hm,?_⟩
    intro p hp
    have he : p ≠ (run r n).pos := by
      intro e
      exact hm ((e.trans hs.pos.symm) ▸ hp)
    change r.board p = LangtonsAnt.flip (run r n).board (run r n).pos p
    rw [flip_other _ he,hc p hp]

theorem Sync.read (h : Sync z s r) (ha : Avoids z s n) (hi : i<n) :
    readColor s i=readColor r i :=
  (h.follow (ha.less (Nat.le_of_lt hi))).1.color (ha _ hi)

def Safe (z : Rung) (s : State) (i : Nat) :=
  ∀ p, live i s.dir (subPoint p s.pos) → ¬z.High p

theorem Sync.preserve (h : Sync z s r) (hi : i<104) (hc : Cycle s i)
    (hv : Safe z s i) : Cycle r i := by
  apply (centered_at hi).mpr
  intro p hp
  rw [← h.pos,← h.dir] at hp
  rw [← h.board _ (hv p hp),← h.pos,← h.dir]
  exact (centered_at hi).mp hc p hp

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Lengthening an internal pair of turns

The first and last comparison bits are kept separately. These bits
will certify least time at both ends, not just entry into some tail.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

variable {z : Rung}

theorem landing (hs : s.pos=z.a) (hd : s.dir=.north)
    (hr : Rung.Ready s.board z k) :
    ∃ C, run s (2+4*k)=⟨C,z.exit,.south⟩ ∧ z.EqualOff s.board C := by
  obtain ⟨B,p,d⟩ := s
  change p=z.a at hs
  change d=.north at hd
  subst p d
  exact Rung.travel hr

theorem exchange (hs : s.pos=z.a) (hd : s.dir=.north)
    (h : Sync z s r) (ha : Rung.Ready s.board z 0)
    (hb : Rung.Ready r.board z k) :
    Sync z (run s 2) (run r (2+4*k)) := by
  obtain ⟨C,e,hc⟩ := landing hs hd ha
  obtain ⟨F,g,hf⟩ := landing (h.pos.symm.trans hs) (h.dir.symm.trans hd) hb
  change run s 2=⟨C,z.exit,.south⟩ at e
  rw [e,g]
  exact ⟨rfl,rfl,fun p hp => (hc p hp).symm.trans ((h.board p hp).trans (hf p hp))⟩

structure Cut (z : Rung) (s : State) (m n : Nat) : Prop where
  first : 1<m
  last : 0<n
  before : Avoids z s m
  arrive : (run s m).pos=z.a
  facing : (run s m).dir=.north
  ready : Rung.Ready (run s m).board z 0
  after : Avoids z (run s (m+2)) n

structure Longer (z : Rung) (s r : State) (t k : Nat) : Prop where
  finite : FiniteSupport r.board
  rear : Sync z (reverseC s) (reverseC r)
  front : Sync z (run s t) (run r (t+4*k))
  early : readColor s 1=readColor r 1
  late : readColor s (t-1)=readColor r (t+4*k-1)

theorem Cut.insert (h : Cut z s m n) (hf : FiniteSupport s.board) (k : Nat) :
    ∃ r, Longer z s r (m+2+n) k := by
  obtain ⟨C,hC,ho,hr⟩ := z.dye k hf
  let r : State := ⟨C,s.pos,s.dir⟩
  have hi : Sync z s r := ⟨rfl,rfl,ho⟩
  obtain ⟨hp,he⟩ := hi.follow h.before
  have hx : Sync z (run s (m+2)) (run r (m+(2+4*k))) := by
    rw [run_add,run_add]
    exact exchange h.arrive h.facing hp h.ready (Rung.transfer hr he)
  have hm := h.first
  have hn := h.last
  refine ⟨r,hC,hi.reverse (h.before 0 (by omega)),?_,hi.read h.before hm,?_⟩
  · rw [show m+2+n+4*k=m+(2+4*k)+n by omega,run_add s (m+2),run_add r (m+(2+4*k))]
    exact (hx.follow h.after).1
  · rw [show m+2+n-1=m+2+(n-1) by omega,show m+2+n+4*k-1=m+(2+4*k)+(n-1) by omega,
      ← read_after,← read_after]
    exact hx.read h.after (by omega)

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Checking the whole infinite tail at a finite list of ray starts

For the common west chart, later visits along one phase ray add
(2,-2). A first position below the two columns, to their right,
or below both of their x+y thresholds excludes the entire ray.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

variable {z : Rung}

def Screen (z : Rung) (i : Nat) (d : Direction) (p : Point) : Prop :=
  ∀ j : Fin 104,
    let q := addPoint p (project i d (place j.val (if j.val<i then 1 else 0)))
    q.2<z.a.2 ∨ (z.a.1<q.1 ∧ z.b.1<q.1) ∨
    (q.1+q.2<z.a.1+z.a.2 ∧ q.1+q.2<z.b.1+z.a.2)

instance (z : Rung) (i : Nat) (d : Direction) (p : Point) :
    Decidable (Screen z i d p) := by
  unfold Screen
  infer_instance

theorem screen_safe (ho : orient i s.dir=.west) (hs : Screen z i s.dir s.pos) :
    Safe z s i := by
  intro p hp hz
  obtain ⟨j,hj,he⟩ := (ray_iff _ _).mpr hp
  generalize indexFor j.val (original i s.dir (subPoint p s.pos))=m at hj he
  have hm : (if j.val<i then 1 else 0 : Nat)≤m := by split <;> omega
  have hg := hs j
  unfold Rung.High at hz
  simp only [project,original,ho,place,subPoint,inverseRotation,rotatePoint,addPoint,
    Prod.mk.injEq] at he hg
  omega

/-- A displayed finite support is checked against its active mask.
There is no bound on the box containing the other black cells. -/
def Fits (c : FiniteState) (i : Nat) :=
  i<104 ∧
  (c.black.all (fun p => decide (subPoint p c.pos ∈ film i c.dir ∨
    ¬live i c.dir (subPoint p c.pos))))=true ∧
  ((film i c.dir).all (fun p => decide (addPoint c.pos p ∈ c.black)))=true

instance (c : FiniteState) (i : Nat) : Decidable (Fits c i) := by
  unfold Fits
  infer_instance

theorem fits_cycle {c : FiniteState} (h : Fits c i) : Cycle c.toState i := by
  apply (centered_at h.1).mpr
  intro p hp
  change decide (p ∈ c.black)=true ↔ subPoint p c.pos ∈ film i c.dir
  rw [decide_eq_true_iff]
  constructor
  · intro he
    have hx := of_decide_eq_true (List.all_eq_true.mp h.2.1 p he)
    exact hx.resolve_right (fun f => f hp)
  · intro he
    have hh := of_decide_eq_true (List.all_eq_true.mp h.2.2 _ he)
    rwa [show addPoint c.pos (subPoint p c.pos)=p by
      apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega] at hh

def Pass (z : Rung) (c : FiniteState) (m : Nat) :=
  ∀ i : Fin m, ¬z.High (c.run i.val).pos

instance (z : Rung) (c : FiniteState) (m : Nat) : Decidable (Pass z c m) := by
  unfold Pass
  infer_instance

theorem pass_avoids {c : FiniteState} (h : Pass z c m) : Avoids z c.toState m := by
  intro i hi
  rw [← FiniteState.toState_run]
  exact h ⟨i,hi⟩

def Door (z : Rung) (c : FiniteState) (m n : Nat) :=
  1<m ∧ 0<n ∧ Pass z c m ∧
  (c.run m).pos=z.a ∧ (c.run m).dir=.north ∧
  decide (z.a ∈ (c.run m).black)=z.left ∧ decide (z.b ∈ (c.run m).black)=z.left ∧
  Pass z (c.run (m+2)) n

instance (z : Rung) (c : FiniteState) (m n : Nat) : Decidable (Door z c m n) := by
  unfold Door
  infer_instance

theorem door_cut {c : FiniteState} (h : Door z c m n) : Cut z c.toState m n := by
  obtain ⟨hm,hn,hp,ha,hd,hx,hy,hr⟩ := h
  refine ⟨hm,hn,pass_avoids hp,?_,?_,?_,?_⟩
  · rw [← FiniteState.toState_run]
    exact ha
  · rw [← FiniteState.toState_run]
    exact hd
  · rw [← FiniteState.toState_run,Rung.Ready]
    exact ⟨hx,hy⟩
  · rw [← FiniteState.toState_run]
    exact pass_avoids hr

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Ordinary clocks and the two outward masks in one coordinate frame
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

variable {z : Rung} {c : FiniteState}

structure Clocks (s : State) (t i : Nat) : Prop where
  positive : 0<t
  phaseLo : 0<i
  phaseHi : i<104
  rear : Cycle (reverseC s) 3
  front : Cycle (run s t) i
  westL : orient 3 (reverseC s).dir=.west
  westR : orient i (run s t).dir=.west
  levelL : measure .west (reverseC s).pos-rank 3= -9
  levelR : measure .west (run s t).pos-rank i=0
  early : readColor s 1=certifiedColor (3+103)
  late : readColor s (t-1)=(!certifiedColor (i+103))

theorem Clocks.witness (h : Clocks s t i) (hf : FiniteSupport s.board) :
    Witness s t .west (-9) 0 t t := by
  have hl := Plane.frame (by decide : 3<104) h.rear
  have hr := Plane.frame h.phaseHi h.front
  rw [h.westL,h.levelL] at hl
  rw [h.westR,h.levelR] at hr
  have h1 := mismatch h.positive h.phaseLo h.phaseHi h.front hr.law h.late
  have hu : run (returning s t) t=reverseC s := reverse_after _ _
  have hx : readColor (returning s t) (t-1)=(!certifiedColor (3+103)) := by
    have ht := h.positive
    have e := read_reverseC_run s 1 (t-1)
    rw [show 1+(t-1)=t by omega,h.early] at e
    exact e
  have h2 := mismatch (s:=returning s t) (v:=drift .west) h.positive
    (by decide : 0<3) (by decide : 3<104)
    (by rw [hu];exact h.rear) (by rw [hu];exact hl.law) hx
  exact ⟨hf,⟨hl,hr⟩,h1.1,h2.1⟩

theorem Clocks.extend (h : Clocks s t i) (g : Longer z s r t k)
    (ha : Safe z (reverseC s) 3) (hb : Safe z (run s t) i) :
    Clocks r (t+4*k) i := by
  have ht := h.positive
  refine ⟨by omega,h.phaseLo,h.phaseHi,g.rear.preserve (by decide) h.rear ha,
    g.front.preserve h.phaseHi h.front hb,?_,?_,?_,?_,g.early.symm.trans h.early,
    g.late.symm.trans h.late⟩
  · rw [← g.rear.dir,h.westL]
  · rw [← g.front.dir,h.westR]
  · rw [← g.rear.pos,h.levelL]
  · rw [← g.front.pos,h.levelR]

def bit (c : FiniteState) := decide (c.pos ∈ c.black)

def Fixture (c : FiniteState) (t i : Nat) :=
  0<t ∧ 0<i ∧ Fits (reverseF c) 3 ∧ Fits (c.run t) i ∧
  orient 3 (reverseF c).dir=.west ∧ orient i (c.run t).dir=.west ∧
  measure .west (reverseF c).pos-rank 3= -9 ∧
  measure .west (c.run t).pos-rank i=0 ∧
  bit (c.run 1)=certifiedColor (3+103) ∧
  bit (c.run (t-1))=(!certifiedColor (i+103))

instance (c : FiniteState) (t i : Nat) : Decidable (Fixture c t i) := by
  unfold Fixture
  infer_instance

theorem fixture_clocks (h : Fixture c t i) : Clocks c.toState t i := by
  obtain ⟨ht,hi,hl,hr,wl,wr,el,er,a,b⟩ := h
  refine ⟨ht,hi,hr.1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← reverseF_correct]
    exact fits_cycle hl
  · rw [← FiniteState.toState_run]
    exact fits_cycle hr
  · rw [← reverseF_correct]
    exact wl
  · rw [← FiniteState.toState_run]
    exact wr
  · rw [← reverseF_correct]
    exact el
  · rw [← FiniteState.toState_run]
    exact er
  · rw [readColor,← FiniteState.toState_run]
    exact a
  · rw [readColor,← FiniteState.toState_run]
    exact b

def Kit (z : Rung) (c : FiniteState) (m n i : Nat) :=
  Fixture c (m+2+n) i ∧ Door z c m n ∧
  Screen z 3 (reverseF c).dir (reverseF c).pos ∧
  Screen z i (c.run (m+2+n)).dir (c.run (m+2+n)).pos

instance (z : Rung) (c : FiniteState) (m n i : Nat) :
    Decidable (Kit z c m n i) := by
  unfold Kit
  infer_instance

def Real (t : Nat) := ∃ s, Witness s t .west (-9) 0 t t

theorem vary (h : Kit z c m n i) (k : Nat) : Real (m+2+n+4*k) := by
  obtain ⟨hc,hd,hl,hr⟩ := h
  have ht := fixture_clocks hc
  obtain ⟨r,hg⟩ := (door_cut hd).insert c.finiteSupport k
  have ha : Safe z (reverseC c.toState) 3 := by
    apply screen_safe ht.westL
    rw [← reverseF_correct]
    exact hl
  have hb : Safe z (run c.toState (m+2+n)) i := by
    apply screen_safe ht.westR
    rw [← FiniteState.toState_run]
    exact hr
  exact ⟨r,(ht.extend hg ha hb).witness hg.finite⟩

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Fixed base clearances for the two-column detours (length eight)

Each seed is verified against the ant update, the two complete
read masks and the required endpoint comparison bits. For the three
detours the verification also covers the entire open column pair.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

/-- Base headings: NESWSWNW. -/
def seed8 : FiniteState :=
  ⟨[(2,1),(2,2),(1,2),(3,1),(4,2),(5,3),(4,3),
    (3,3),(2,3),(2,4),(1,4),(0,3),(0,2),(-2,1),
    (-3,1),(-4,1),(-5,2),(-6,2),(-7,1),(-7,0),(-6,-1),
    (-5,-2),(-4,-2),(-6,-2),(-6,-3),(-3,-3),(-2,-3),(-1,-2),
    (-2,-1),(-1,0)],(0,0),.west⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem check8 : Fixture seed8 8 68 := by
  decide +kernel

theorem base8 : Real 8 :=
  ⟨_,(fixture_clocks check8).witness seed8.finiteSupport⟩

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Fixed base clearances for a two-column detour (fourteen)

Each seed is verified against the ant update, the two complete
read masks and the required endpoint comparison bits. For the three
detours the verification also covers the entire open column pair.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

/-- Base headings: NESWSWNWNWNWSW. -/
def seed14 : FiniteState :=
  ⟨[(2,1),(2,2),(1,2),(3,1),(4,2),(5,3),(4,3),
    (3,3),(2,3),(2,4),(1,4),(0,3),(0,2),(-5,2),
    (-6,2),(-7,1),(-7,0),(-6,-1),(-5,-2),(-4,-2),(-6,-2),
    (-6,-3),(-3,-3),(-2,-3),(-1,-2),(-2,-1),(-3,0),(-4,0),
    (-1,0),(-2,1),(-3,2),(-4,2)],(0,0),.west⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem check14 : Kit ⟨(-3,2),true⟩ seed14 11 1 74 := by
  decide +kernel

theorem base14 (k : Nat) : Real (14+4*k) := vary check14 k

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Fixed base clearances for a two-column detour (sixteen)

Each seed is verified against the ant update, the two complete
read masks and the required endpoint comparison bits. For the three
detours the verification also covers the entire open column pair.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

/-- Base headings: NESWSWNWNWNWNWSW. -/
def seed16 : FiniteState :=
  ⟨[(2,1),(2,2),(1,2),(3,1),(4,2),(5,3),(4,3),
    (3,3),(2,3),(2,4),(1,4),(0,3),(0,2),(-6,2),
    (-7,1),(-7,0),(-6,-1),(-5,-2),(-4,-2),(-6,-2),(-6,-3),
    (-3,-3),(-2,-3),(-1,-2),(-2,-1),(-3,0),(-4,0),(-1,0),
    (-2,1),(-3,2),(-4,3),(-5,3)],(0,0),.west⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem check16 : Kit ⟨(-4,3),true⟩ seed16 13 1 76 := by
  decide +kernel

theorem base16 (k : Nat) : Real (16+4*k) := vary check16 k

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Fixed base clearances for a two-column detour (twentythree)

Each seed is verified against the ant update, the two complete
read masks and the required endpoint comparison bits. For the three
detours the verification also covers the entire open column pair.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

/-- Base headings: NESWSWNWNWNWNWNWSWSWSES. -/
def seed23 : FiniteState :=
  ⟨[(2,1),(2,2),(1,2),(3,1),(4,2),(5,3),(4,3),
    (3,3),(2,3),(2,4),(1,4),(0,3),(0,2),(-7,0),
    (-6,-1),(-5,-2),(-4,-2),(-6,-2),(-6,-3),(-3,-3),(-2,-3),
    (-1,-2),(-2,-1),(-3,0),(-4,0),(-1,0),(-2,1),(-3,2),
    (-4,3),(-5,4),(-6,4),(-7,3),(-8,2),(-8,1)],(0,0),.west⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem check23 : Kit ⟨(-5,4),true⟩ seed23 15 6 79 := by
  decide +kernel

theorem base23 (k : Nat) : Real (23+4*k) := vary check23 k

end LangtonsAnt.Bilateral.Hairpin.Rise

/-!
# Joint clocks in the overlapping case at separation nine

The exact central length t=A+B−T is measured before padding. The
four progressions below provide actual unpadded cores with **both**
least clocks equal to t. Ten small values are expressly left open.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Rise
open TimeReversal Onset Onset.Cost Plate Plane

variable {k n m i t : Nat} {p : Point} {B C F : Board} {s r u : State}

variable {T A B' : Nat} {L R : Int} {q : Direction}

theorem base5 : Real 5 := by
  have h := Margin.least_core (L:=-9) (R:=0) (by decide) (by decide) .west
  rw [show Margin.least ((0:Int)- -9).natAbs=5 by decide] at h
  exact h

theorem base21 (k : Nat) : Real (21+4*k) :=
  ⟨_,(Pump.family k).witness⟩

theorem residues (ht : 20≤t) :
    (∃ k, t=16+4*k) ∨ (∃ k, t=21+4*k) ∨
    (∃ k, t=14+4*k) ∨ (∃ k, t=23+4*k) := by
  rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h
  · exact Or.inl ⟨(t-16)/4,by omega⟩
  · exact Or.inr (Or.inl ⟨(t-21)/4,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(t-14)/4,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(t-23)/4,by omega⟩))

theorem eventual (ht : 20≤t) : Real t := by
  rcases residues ht with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact base16 k
  · exact base21 k
  · exact base14 k
  · exact base23 k

def Remaining (t : Nat) :=
  t=6 ∨ t=7 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=15 ∨ t=17 ∨ t=19

theorem realized (ht : 5≤t) (he : ¬Remaining t) : Real t := by
  unfold Remaining at he
  rcases (show t=5 ∨ t=8 ∨ t=14 ∨ t=16 ∨ t=18 ∨ 20≤t by omega)
    with rfl|rfl|rfl|rfl|rfl|h
  · exact base5
  · exact base8
  · exact base14 0
  · exact base16 0
  · exact base14 1
  · exact eventual h

theorem placed (hd : (R-L).natAbs=9) (h : Real t) (q : Direction) :
    ∃ s, Witness s t q L R t t := by
  obtain ⟨s,h⟩ := h
  apply Placement.oriented
  exact ⟨s,.west,-9,0,h,by omega⟩

def Price (D T A B : Nat) := A≤T ∧ B≤T ∧ D%2=1 ∧ T+Margin.least D≤A+B

theorem finite (hd : 9≤(R-L).natAbs)
    (he : (R-L).natAbs=9 → ¬Remaining (A+B'-T)) :
    (∃ s, Witness s T q L R A B') ↔ Price (R-L).natAbs T A B' := by
  constructor
  · rintro ⟨s,h⟩
    exact Margin.price h.joined h.forward h.backward
  · rintro ⟨ha,hb,ho,ht⟩
    by_cases e : (R-L).natAbs=9
    · rw [Margin.least,ite_eq_left e] at ht
      obtain ⟨s,h⟩ := placed e (realized (by omega) (he e)) q
      obtain ⟨r,g⟩ := h.pad (T-B') (T-A)
      rw [show A+B'-T+(T-B')+(T-A)=T by omega,show A+B'-T+(T-B')=A by omega,
        show A+B'-T+(T-A)=B' by omega] at g
      exact ⟨r,g⟩
    · rw [Margin.least,ite_eq_right e] at ht
      apply (Placement.finite (by omega)).mpr
      exact ⟨ha,hb,by omega,ho,by unfold top;omega⟩

theorem arbitrary (hd : 9≤(R-L).natAbs)
    (he : (R-L).natAbs=9 → ¬Remaining (A+B'-T)) :
    (∃ s, Joined s T q L R ∧ Physical s A ∧ Physical (returning s T) B') ↔
      Price (R-L).natAbs T A B' := by
  constructor
  · rintro ⟨s,h,hf,hb⟩
    exact Margin.price h hf hb
  · intro h
    obtain ⟨s,g⟩ := (finite (q:=q) hd he).mpr h
    exact ⟨s,g.joined,g.forward,g.backward⟩

theorem nine (hd : (R-L).natAbs=9) (he : ¬Remaining (A+B'-T)) :
    (∃ s, Witness s T q L R A B') ↔ A≤T ∧ B'≤T ∧ T+5≤A+B' := by
  rw [finite (by omega) (fun _ => he),Price,hd,Margin.least]
  simp

theorem nine_eventual (hd : (R-L).natAbs=9) (ht : T+20≤A+B') :
    (∃ s, Witness s T q L R A B') ↔ A≤T ∧ B'≤T := by
  rw [nine hd (by unfold Remaining;omega)]
  omega

end LangtonsAnt.Bilateral.Hairpin.Rise
