import BilateralEnds
import HairpinGap

/-!
# What two complete pose paths determine

The two initial viewpoints are s and its reversal at time zero.
Both pose paths are fixed at every nonnegative time in each view.
No initial board assumption is needed for equivalence with agreement
on the two-sided query set. In particular the read colors are forced.
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}

def Path (s r : State) := ∀ n : Nat,
  (run s n).pos=(run r n).pos ∧ (run s n).dir=(run r n).dir

def Both (s r : State) := Path s r ∧ Path (reverseC s) (reverseC r)

structure Match (s r : State) : Prop where
  pos : s.pos=r.pos
  dir : s.dir=r.dir
  ink : ∀ p, Body s p → s.board p=r.board p

theorem Path.read (h : Path s r) (k : Nat) : readColor s k=readColor r k := by
  have he := (h (k+1)).2
  rw [run_succ,run_succ] at he
  change turn (readColor s k) (run s k).dir=turn (readColor r k) (run r k).dir at he
  rw [(h k).2] at he
  exact turn_color_injective _ he

theorem Path.agree (h : Path s r) (hp : Scanned s p) : s.board p=r.board p := by
  obtain ⟨k,hk⟩ := hp
  have hc : (run s k).board p=(run r k).board p := by
    have e := h.read k
    rw [readColor,readColor,← (h k).1,hk] at e
    exact e
  exact reflect_bit (f:=fun q => q) (fun e => e) (fun j => (h j).1) p k hc

theorem Both.matching (h : Both s r) : Match s r := by
  have h0 : s.pos=r.pos := (h.1 0).1
  refine ⟨h0,(h.1 0).2,?_⟩
  intro p hp
  rcases hp with a|a
  · exact h.1.agree a
  · by_cases e : p=s.pos
    · subst p
      exact h.1.agree (current s)
    · have hc := h.2.agree a
      change flip s.board s.pos p=flip r.board r.pos p at hc
      rwa [← h0,flip_other _ e,flip_other _ e] at hc

theorem Match.current (h : Match s r) : s.board s.pos=r.board r.pos := by
  rw [h.ink _ (Or.inl (Bilateral.current s)),h.pos]

theorem Match.flipped (h : Match s r) (hp : Body s p) :
    flip s.board s.pos p=flip r.board r.pos p := by
  rw [← h.pos]
  by_cases e : p=s.pos
  · subst p
    rw [flip_same,flip_same,h.ink _ hp]
  · rw [flip_other _ e,flip_other _ e,h.ink _ hp]

theorem Match.reverse (h : Match s r) : Match (reverseC s) (reverseC r) := by
  refine ⟨h.pos,?_,fun p hp => h.flipped ((body_turn s p).mp hp)⟩
  simp only [reverseC,h.current,h.dir]

theorem Match.step (h : Match s r) : Match (step s) (step r) := by
  refine ⟨?_,?_,fun p hp => h.flipped ((body_next s p).mp hp)⟩
  · change move s.pos (turn (s.board s.pos) s.dir)=move r.pos (turn (r.board r.pos) r.dir)
    rw [h.current,h.pos,h.dir]
  · change turn (s.board s.pos) s.dir=turn (r.board r.pos) r.dir
    rw [h.current,h.dir]

theorem Match.later (h : Match s r) (k : Nat) : Match (run s k) (run r k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [run_succ,run_succ];exact ih.step

theorem Match.path (h : Match s r) : Path s r :=
  fun k => ⟨(h.later k).pos,(h.later k).dir⟩

theorem paths_iff : Both s r ↔ Match s r :=
  ⟨Both.matching,fun h => ⟨h.path,h.reverse.path⟩⟩

theorem Both.body (h : Both s r) (p : Point) : Body s p ↔ Body r p := by
  simp only [Body,Scanned,fun k => (h.1 k).1,fun k => (h.2 k).1]

end LangtonsAnt.Bilateral.Trim

/-!
# Erase exactly the unqueried ink

For arbitrary boards this is an extensional definition. Below we
will compute the same state from any two standard phase times using
finite lists instead.
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}

noncomputable def least (s : State) : State := by
  classical
  exact ⟨fun p => if Body s p then s.board p else false,s.pos,s.dir⟩

theorem black (s : State) (p : Point) :
    (least s).board p=true ↔ Body s p ∧ s.board p=true := by
  classical
  by_cases h : Body s p <;> simp [least,h]

theorem same (s : State) : Both s (least s) := by
  apply paths_iff.mpr
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [black]
  exact ⟨fun h => ⟨hp,h⟩,And.right⟩

theorem bare (s : State) : Bare (least s) :=
  fun p hp => ((same s).body p).mp ((black _ _).mp hp).1

theorem canonical : Both s r ∧ Bare r ↔ r=least s := by
  constructor
  · rintro ⟨h,hb⟩
    have e : r.board=(least s).board := by
      funext p
      apply Bool.eq_iff_iff.mpr
      rw [black]
      constructor
      · intro hp
        have hv := (h.body p).mpr (hb p hp)
        exact ⟨hv,(h.matching.ink _ hv).trans hp⟩
      · rintro ⟨hv,hp⟩
        exact (h.matching.ink _ hv).symm.trans hp
    have a : r.pos=(least s).pos := h.matching.pos.symm
    have b : r.dir=(least s).dir := h.matching.dir.symm
    calc
      r = ⟨r.board,r.pos,r.dir⟩ := rfl
      _ = ⟨(least s).board,(least s).pos,(least s).dir⟩ := by rw [e,a,b]
      _ = least s := rfl
  · rintro rfl
    exact ⟨same s,bare s⟩

theorem minimal (h : Both s r) (hp : (least s).board p=true) : r.board p=true := by
  obtain ⟨hv,hb⟩ := (black _ _).mp hp
  exact (h.matching.ink _ hv).symm.trans hb

theorem fixed_iff (s : State) : least s=s ↔ Bare s := by
  constructor
  · intro h
    exact h ▸ bare s
  · intro h
    exact (canonical.mp ⟨⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,h⟩).symm

theorem reverse (s : State) : reverseC (least s)=least (reverseC s) :=
  canonical.mp ⟨paths_iff.mpr (same s).matching.reverse,(bare s).far 0⟩

theorem later (s : State) (n : Nat) : run (least s) n=least (run s n) := by
  have hb := ((bare s).far n).far 0
  rw [run_zero,reverseC_involutive] at hb
  exact canonical.mp ⟨paths_iff.mpr ((same s).matching.later n),hb⟩

theorem bare_finite_iff (s : State) :
    FiniteSupport (least s).board ↔ ∃ X : List Point, ∀ p, Body s p → s.board p=true → p ∈ X := by
  constructor
  · rintro ⟨X,hX⟩
    exact ⟨X,fun p hp he => hX p ((black _ _).mpr ⟨hp,he⟩)⟩
  · rintro ⟨X,hX⟩
    exact ⟨X,fun p hp => let h := (black _ _).mp hp; hX p h.1 h.2⟩

end LangtonsAnt.Bilateral.Trim

/-!
# Transport of phase and clock assertions

The positive period and displacement are kept verbatim. These
statements concern the same absolute frame, without a rotation,
translation, phase adjustment or time shift.
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}

theorem Path.law (h : Path s r) (t n : Nat) (v : Point) :
    HighwayFrom s t n v ↔ HighwayFrom r t n v := by
  simp only [HighwayFrom,fun k => (h k).1,fun k => (h k).2]

theorem Path.standard (h : Path s r) (t : Nat) (v : Point) :
    StandardHighwayFrom s t v ↔ StandardHighwayFrom r t v := by
  simp only [StandardHighwayFrom,h.law,h.read]

theorem Path.physical (h : Path s r) (t : Nat) : Physical s t ↔ Physical r t := by
  simp only [Physical,h.law]

theorem Path.canonical (h : Path s r) (t : Nat) : Canonical s t ↔ Canonical r t := by
  simp only [Canonical,h.standard]

theorem Path.cycle (h : Path s r) (i : Nat) : Cycle s i ↔ Cycle r i := by
  simp only [Cycle,h.read]

theorem Path.tail (h : Path s r) : Tail s ↔ Tail r := by
  simp only [Tail,h.physical,h.standard]

theorem Path.eventual (h : Path s r) : EventuallyStandard s ↔ EventuallyStandard r := by
  simp only [EventuallyStandard,h.standard]

theorem forward (s : State) (n : Nat) : Both (run s n) (run (least s) n) :=
  paths_iff.mpr ((same s).matching.later n)

theorem backward (s : State) (n : Nat) :
    Both (reverseC (run s n)) (reverseC (run (least s) n)) :=
  paths_iff.mpr ((forward s n).matching.reverse)

theorem opposite (s : State) (n : Nat) :
    run (reverseC (least s)) n=least (run (reverseC s) n) := by
  rw [reverse,later]

open Hairpin Hairpin.Plane

theorem Path.framed {d : Direction} {L : Int} (h : Path s r) (g : Frame s d L) :
    Frame r d L := by
  refine ⟨h.tail.mp g.tail,(h.law _ _ _).mp g.law,⟨?_,?_⟩⟩
  · intro k
    rw [← (h k).1]
    exact g.strip.bounded k
  · intro a N
    obtain ⟨k,hk,he⟩ := g.strip.returns a N
    exact ⟨k,hk,by rwa [← (h k).1]⟩

theorem joined {d : Direction} {L R : Int} (g : Joined s t d L R) :
    Joined (least s) t d L R :=
  ⟨(same s).2.framed g.left,(forward s t).1.framed g.right⟩

end LangtonsAnt.Bilateral.Trim

/-!
# Exactly the black sites queried on an immediate standard tail
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}

open Hairpin

theorem scanned_at (hi : i<104) (h : Cycle s i) (p : Point) :
    Scanned s p ↔ live i s.dir (subPoint p s.pos) := by
  let q := negPoint s.pos
  have hw (x : Point) : world .north q x=subPoint x s.pos := by
    apply Prod.ext <;> simp only [world,q,negPoint,rotatePoint,addPoint,subPoint] <;> omega
  have hp : (pose .north q s).pos=(0,0) := by
    change world .north q s.pos=(0,0)
    rw [hw]
    apply Prod.ext <;> simp only [subPoint] <;> omega
  have hd : (pose .north q s).dir=s.dir := by
    change rotateDir .north s.dir=s.dir
    cases s.dir <;> rfl
  rw [← posed_scan s .north q p,hw]
  exact scanned_live hi (h.pose_cycle _ _) hp hd _

def mandatory (s : State) (i : Nat) :=
  (film i s.dir).map (addPoint s.pos)

theorem mandatory_mem (s : State) (i : Nat) (p : Point) :
    p ∈ mandatory s i ↔ subPoint p s.pos ∈ film i s.dir := by
  rw [mandatory,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [subPoint_addPoint]
  · exact fun h => ⟨_,h,by apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega⟩

theorem mandatory_exact (hi : i<104) (h : Cycle s i) (p : Point) :
    p ∈ mandatory s i ↔ Scanned s p ∧ s.board p=true := by
  rw [mandatory_mem,scanned_at hi h]
  constructor
  · intro hp
    have hv := film_active hi hp
    exact ⟨hv,((centered_at hi).mp h p hv).mpr hp⟩
  · rintro ⟨hp,hb⟩
    exact ((centered_at hi).mp h p hp).mp hb

theorem mandatory_length (s : State) (i : Nat) :
    (mandatory s i).length=(mask i).length := by
  rw [mandatory,List.length_map,film,List.length_map]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem base_mask :
    (mask 0).length=16 ∧ ∀ p ∈ mask 0, Near (dial 0) p 6 := by
  decide +kernel

theorem mandatory_near (hi : i<104) (hp : p ∈ mandatory s i) :
    Near s.pos p (if i=0 then 6 else 7) := by
  have hh := (mandatory_mem s i p).mp hp
  by_cases hz : i=0
  · subst i
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hh
    have ha := base_mask.2 u hu
    rw [ite_eq_left rfl]
    unfold project at he
    generalize orient 0 s.dir=d at he
    cases d <;> simp only [Near,subPoint,rotatePoint,Prod.mk.injEq] at he ha ⊢ <;> omega
  · have e := Plate.small_film hi _ _ hh
    rw [ite_eq_right hz]
    unfold Plate.Box Near at e
    unfold Near
    simp only [subPoint] at e
    omega

end LangtonsAnt.Bilateral.Trim

/-!
# An arbitrary finite prefix ending at a known phase

The prefix list records departures, not arrivals. Only the cells absent
from this list can be credited to the final mandatory mask without also
checking the prefix parity.
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}


def visits (s : State) (n : Nat) :=
  (List.range n).map (fun k => (run s k).pos)

def arm (s : State) (n i : Nat) :=
  visits s n ++ mandatory (run s n) i

theorem visit_iff : p ∈ visits s n ↔ ∃ k, k<n ∧ (run s k).pos=p := by
  simp only [visits,List.mem_map,List.mem_range]

theorem unchanged (h : p ∉ visits s n) : (run s n).board p=s.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ha : p≠(run s n).pos :=
      fun e => h (visit_iff.mpr ⟨n,by omega,e.symm⟩)
    change flip (run s n).board (run s n).pos p=_
    rw [flip_other _ ha]
    apply ih
    intro hs
    obtain ⟨k,hk,hv⟩ := visit_iff.mp hs
    exact h (visit_iff.mpr ⟨k,by omega,hv⟩)

theorem arm_length (s : State) (n i : Nat) :
    (arm s n i).length=n+(mask i).length := by
  rw [arm,List.length_append,visits,List.length_map,List.length_range,mandatory_length]

theorem arm_scan (hi : i<104) (h : Cycle (run s n) i)
    (hp : p ∈ arm s n i) : Scanned s p := by
  rcases List.mem_append.mp hp with h₀|h₁
  · obtain ⟨k,_,he⟩ := visit_iff.mp h₀
    exact ⟨k,he⟩
  · obtain ⟨k,he⟩ := ((mandatory_exact hi h p).mp h₁).1
    exact ⟨n+k,by rwa [run_add]⟩

theorem arm_complete (hi : i<104) (h : Cycle (run s n) i)
    (hv : Scanned s p) (hb : s.board p=true) : p ∈ arm s n i := by
  apply List.mem_append.mpr
  by_cases he : p ∈ visits s n
  · exact Or.inl he
  right
  apply (mandatory_exact hi h p).mpr
  obtain ⟨k,hk⟩ := hv
  have hn : n≤k := Nat.le_of_not_gt (fun f => he (visit_iff.mpr ⟨k,f,hk⟩))
  exact ⟨⟨k-n,by rwa [← run_add, Nat.add_sub_of_le hn]⟩,(unchanged he).trans hb⟩

theorem one (p : Point) (d : Direction) : Near p (move p d) 1 := by
  cases d <;> simp only [Near,move] <;> omega

theorem pair (p : Point) (d : Direction) (b : Bool) :
    Near p (move (move p d) (turn b d)) 1 := by
  cases d <;> cases b <;> simp [Near,move,turn,Direction.left,Direction.right] <;> omega

theorem two (s : State) : Near s.pos (step (step s)).pos 1 :=
  pair s.pos (step s).dir ((step s).board (step s).pos)

theorem positions (s : State) (n : Nat) :
    Near s.pos (run s n).pos ((n+1)/2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [Near]
    | 1 => exact one s.pos (step s).dir
    | k+2 =>
      have a := ih k (by omega)
      have b := two (run s k)
      rw [run_succ,run_succ]
      unfold Near at a b ⊢
      omega

theorem arm_near (hi : i<104) (hp : p ∈ arm s n i) :
    Near s.pos p ((n+1)/2 + if i=0 then 6 else 7) := by
  rcases List.mem_append.mp hp with h₀|h₁
  · obtain ⟨k,hk,rfl⟩ := visit_iff.mp h₀
    have hv := positions s k
    unfold Near at hv ⊢
    omega
  · have ha := positions s n
    have hb := mandatory_near hi h₁
    unfold Near at ha hb ⊢
    omega

end LangtonsAnt.Bilateral.Trim

/-!
# A finite exact snapshot from two arbitrary phase times

The reverse arm is read on the toggled board. At the common
head the forward arm alone suffices. Both the cover and the
snapshot may contain repeated entries; claims about their lengths
do not count overlap as additional mandatory ink.
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}


variable {j : Nat}

def cover (s : State) (a i b j : Nat) :=
  arm s a i ++ arm (reverseC s) b j

def snapshot (s : State) (a i b j : Nat) : FiniteState :=
  ⟨(cover s a i b j).filter s.board,s.pos,s.dir⟩

/-- The two numbered phases are allowed to differ. -/
structure Marks (s : State) (a i b j : Nat) : Prop where
  left : i<104
  right : j<104
  front : Cycle (run s a) i
  rear : Cycle (run (reverseC s) b) j

theorem Marks.in_body (h : Marks s a i b j) (hp : p ∈ cover s a i b j) : Body s p := by
  rcases List.mem_append.mp hp with ha|hb
  · exact Or.inl (arm_scan h.left h.front ha)
  · exact Or.inr (arm_scan h.right h.rear hb)

theorem Marks.separate (h : Marks s a i b j) (hp : (least s).board p=true) :
    p ∈ arm s a i ∨ (p≠s.pos ∧ p ∈ arm (reverseC s) b j) := by
  obtain ⟨hv,hb⟩ := (black _ _).mp hp
  by_cases e : p=s.pos
  · subst p
    exact Or.inl (arm_complete h.left h.front (current s) hb)
  rcases hv with hf|hr
  · exact Or.inl (arm_complete h.left h.front hf hb)
  · have hx : (reverseC s).board p=true := (flip_other s.board e).trans hb
    exact Or.inr ⟨e,arm_complete h.right h.rear hr hx⟩

theorem Marks.in_cover (h : Marks s a i b j) (hp : (least s).board p=true) :
    p ∈ cover s a i b j :=
  List.mem_append.mpr ((h.separate hp).imp_right And.right)

theorem Marks.exact (h : Marks s a i b j) :
    (snapshot s a i b j).toState=least s := by
  have he : (snapshot s a i b j).toState.board=(least s).board := by
    funext p
    apply Bool.eq_iff_iff.mpr
    change decide (p ∈ (cover s a i b j).filter s.board)=true ↔ _
    rw [decide_eq_true_iff,List.mem_filter]
    exact ⟨fun hp => (black s p).mpr ⟨h.in_body hp.1,hp.2⟩,
      fun hp => ⟨h.in_cover hp,((black _ _).mp hp).2⟩⟩
  exact congrArg (fun f => State.mk f s.pos s.dir) he

theorem Marks.finite (h : Marks s a i b j) : FiniteSupport (least s).board :=
  ⟨cover s a i b j,fun _ => h.in_cover⟩

theorem cover_length (s : State) (a i b j : Nat) :
    (cover s a i b j).length=a+b+(mask i).length+(mask j).length := by
  rw [cover,List.length_append,arm_length,arm_length]
  omega

def extent (n i : Nat) := (n+1)/2 + if i=0 then 6 else 7

theorem Marks.fit (h : Marks s a i b j) :
    Fits (least s) (a+b+(mask i).length+(mask j).length)
      (max (extent a i) (extent b j)) := by
  refine ⟨cover s a i b j,⟨Nat.le_of_eq (cover_length _ _ _ _ _),?_⟩,fun _ => h.in_cover⟩
  intro p hp
  change Near s.pos p _
  rcases List.mem_append.mp hp with ha|hb
  · have hx : Near s.pos p (extent a i) := arm_near h.left ha
    unfold Near at hx ⊢
    omega
  · have hx : Near s.pos p (extent b j) := arm_near (s:=reverseC s) h.right hb
    unfold Near at hx ⊢
    omega

end LangtonsAnt.Bilateral.Trim

/-!
# Two standard tails force finite ink on the complete orbit

Neither the statement nor the canonical budget requires a finite
initial board. The **converse** from finite queried ink to two
eventual standard tails below uses the entire highway conjecture.
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}


variable {v w : Point}

def FiniteInk (s : State) :=
  ∃ X : List Point, ∀ p, Body s p → s.board p=true → p ∈ X

theorem zero_cycle (h : StandardHighwayFrom s a v) : Cycle (run s a) 0 := by
  intro k
  rw [read_after,h.2,standardColor_eq_certifiedColor,Nat.zero_add]

theorem canonical_marks (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) : Marks s a 0 b 0 :=
  ⟨by decide,by decide,zero_cycle h,zero_cycle g⟩

theorem canonical_fit (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) :
    Fits (least s) (a+b+32) ((max a b+1)/2+6) := by
  have hf := (canonical_marks h g).fit
  rw [base_mask.1,show a+b+16+16=a+b+32 by omega,
    show max (extent a 0) (extent b 0)=(max a b+1)/2+6 by unfold extent;rw [ite_eq_left rfl];omega] at hf
  exact hf

theorem canonical_snapshot (h : StandardHighwayFrom s a v)
    (g : StandardHighwayFrom (reverseC s) b w) :
    (snapshot s a 0 b 0).toState=least s := (canonical_marks h g).exact

theorem finite_ink (h : EventuallyStandard s) (g : EventuallyStandard (reverseC s)) :
    FiniteInk s := by
  obtain ⟨_,_,_,ha⟩ := h
  obtain ⟨_,_,_,hb⟩ := g
  exact (bare_finite_iff s).mp (canonical_marks ha hb).finite

theorem ink_of_finite (hf : FiniteSupport s.board) : FiniteInk s := by
  obtain ⟨l,hl⟩ := hf
  exact ⟨l,fun p _ => hl p⟩

theorem FiniteInk.eventual (hf : FiniteInk s) (hc : HighwayConjecture) :
    EventuallyStandard s ∧ EventuallyStandard (reverseC s) := by
  have he := (bare_finite_iff s).mpr hf
  exact ⟨(same s).1.eventual.mpr (hc _ he),
    (same s).2.eventual.mpr (hc _ (reverseC_finiteSupport he))⟩

theorem conjecture_iff :
    HighwayConjecture ↔ ∀ s, (EventuallyStandard s ∧ EventuallyStandard (reverseC s)) ↔
      FiniteInk s := by
  exact ⟨fun h _ => ⟨fun g => finite_ink g.1 g.2,fun hf => hf.eventual h⟩,
    fun h s hs => ((h s).mpr (ink_of_finite hs)).1⟩

theorem bare_iff :
    HighwayConjecture ↔ ∀ s, FiniteSupport s.board → Bare s → EventuallyStandard s := by
  constructor
  · exact fun h s hs _ => h s hs
  · intro h s hs
    exact (same s).1.eventual.mpr (h _ ((bare_finite_iff s).mpr (ink_of_finite hs)) (bare s))

end LangtonsAnt.Bilateral.Trim

/-!
# Removing finite support as an existence condition on bridges

This is a replacement in the original coordinates and without
changing either complete orbit. There is no requirement on the
distance between the two strips, the bridge length or the clocks.
-/
namespace LangtonsAnt.Bilateral.Trim
open TimeReversal Onset Onset.Cost

variable {s r u : State} {p q : Point} {i k n m a b t : Nat}


open Hairpin Hairpin.Plane

variable {d : Direction} {L R : Int}

theorem numbered (h : Tail s) : ∃ i, i<104 ∧ Cycle s i := by
  obtain ⟨i,h⟩ := cycle_of_tail h
  exact ⟨i%104,by omega,h.short⟩

theorem endpoints (h : Tail (reverseC s)) (g : Tail (run s t)) :
    ∃ i j, Marks s t i 0 j := by
  obtain ⟨i,hi,ha⟩ := numbered g
  obtain ⟨j,hj,hb⟩ := numbered h
  exact ⟨i,j,hi,hj,ha,hb⟩

theorem at_bridge (h : Joined s t d L R) :
    ∃ i j, Marks s t i 0 j ∧ (snapshot s t i 0 j).toState=least s ∧
      Fits (least s) (t+(mask i).length+(mask j).length) ((t+1)/2+7) := by
  obtain ⟨i,j,hg⟩ := endpoints h.left.tail h.right.tail
  refine ⟨i,j,hg,hg.exact,?_⟩
  obtain ⟨l,⟨hl,hr⟩,hp⟩ := hg.fit
  refine ⟨l,⟨hl,?_⟩,hp⟩
  intro p he
  have hx := hr p he
  have hm : max (extent t i) (extent 0 j) ≤ (t+1)/2+7 := by
    unfold extent
    split <;> split <;> omega
  unfold Near at hx ⊢
  omega

theorem witness (h : Joined s t d L R)
    (hf : Physical s a) (hb : Physical (returning s t) b) :
    Witness (least s) t d L R a b := by
  obtain ⟨_,_,hg⟩ := endpoints h.left.tail h.right.tail
  exact ⟨hg.finite,joined h,((same s).1.physical _).mp hf,((backward s t).1.physical _).mp hb⟩

theorem witnesses (t a b : Nat) (d : Direction) (L R : Int) :
    (∃ s, Joined s t d L R ∧ Physical s a ∧ Physical (returning s t) b) ↔
    (∃ r, Witness r t d L R a b ∧ Bare r) := by
  constructor
  · rintro ⟨s,h,hf,hb⟩
    exact ⟨least s,witness h hf hb,bare s⟩
  · rintro ⟨r,h,_⟩
    exact ⟨r,h.joined,h.forward,h.backward⟩

theorem finite_iff (t a b : Nat) (d : Direction) (L R : Int) :
    (∃ s, Joined s t d L R ∧ Physical s a ∧ Physical (returning s t) b) ↔
    (∃ r, Witness r t d L R a b) := by
  constructor
  · rintro ⟨s,h,hf,hb⟩
    exact ⟨least s,witness h hf hb⟩
  · rintro ⟨r,h⟩
    exact ⟨r,h.joined,h.forward,h.backward⟩

end LangtonsAnt.Bilateral.Trim
