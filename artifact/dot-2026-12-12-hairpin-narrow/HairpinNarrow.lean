import HairpinGap

/-! ### HairpinGauges -/
/-!
# Reading absolute strip offsets in a local chart

The comparison table uses axes centered at the reverse of the
left head and turns it to face north. Offset differences, but not
the two minima individually, are unchanged by this normalization.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Plane
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {n i j T : Nat} {q d : Direction} {L R : Int} {B : Board}

theorem measure_add (q : Direction) (a b : Point) :
    measure q (addPoint a b)=measure q a+measure q b := by
  cases q <;> simp only [measure,inverseRotation,rotatePoint,addPoint] <;> omega

theorem align (o : Direction) (h : rotatePoint o (drift d)=drift q) (p : Point) :
    measure q (rotatePoint o p)=measure d p := by
  cases o <;> cases d <;> cases q <;>
    first | (exfalso; exact absurd h (by decide)) |
      (simp only [measure,inverseRotation,rotatePoint] <;> omega)

def offset (i j : Nat) (p : Point) := measure (orient j .north) p + rank j-rank i

theorem Frame.at_phase (h : Frame s q L) (hi : i<104) (hf : Cycle s i) :
    L=measure q s.pos-rank i := by
  obtain ⟨e,f⟩ := h.unique (frame hi hf)
  rw [← e] at f
  exact f

theorem chart_offset (h : Joined s (n+1) q L R) (hi : i<104) (hj : j<104)
    (hc : Chart s n i j B) :
    R-L=offset i j (run (post B) n).pos := by
  obtain ⟨o,p,he,hf⟩ := hc.pose
  have a := h.left
  have b := h.right
  rw [he] at a
  rw [hf] at b
  have l := a.at_phase hj (hc.backward.pose_cycle o p)
  have r := b.at_phase hi (hc.forward.pose_cycle o p)
  have hw : rotatePoint o (drift (orient j .north))=drift q := wind_pose hj hc.backward a.law
  change L=measure q (addPoint p (rotatePoint o (0,0)))-rank j at l
  change R=measure q (addPoint p (rotatePoint o (run (post B) n).pos))-rank i at r
  rw [rotatePoint_zero,addPoint_zero] at l
  rw [measure_add,align o hw] at r
  unfold offset
  omega

theorem no_earlier (h : Physical s (n+1)) : ¬Tail (run s n) := by
  rintro ⟨⟨⟨P,v,hP,hw⟩,_⟩,_⟩
  have hx : HighwayFrom s n P v := by
    intro k hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa only [← run_add,← Nat.add_assoc] using hw l (Nat.zero_le _)
  have := h.2 n P hP v hx
  omega

theorem Core.phases (h : Core s (n+1) q L R) :
    ∃ g ∈ delays, ∃ k ∈ delays, ∃ B, Chart s n (104-g) (104-k) B := by
  have hf := h.joined.right.tail
  rw [run_succ] at hf
  have hb : Tail (step (reverseC (step s))) := by
    rw [step_reverseC_step]
    exact h.joined.left.tail
  have hn := no_earlier h.backward
  rw [returning,show n+1=1+n by omega,run_reverseC_run] at hn
  change ¬Tail (reverseC (step s)) at hn
  obtain ⟨g,hg,_,_,ha⟩ := critical (no_earlier h.forward) hf
  obtain ⟨k,hk,_,_,hy⟩ := critical hn hb
  have hi : 104-g<104 := by have := range_check _ hg;omega
  have hj : 104-k<104 := by have := range_check _ hk;omega
  rw [step_reverseC_step] at hy
  exact ⟨g,hg,k,hk,form_chart h.joined.bridge hi hj ha hy⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem first_offsets : ∀ a ∈ exceptions, a.1<104 ∧ a.2<104 ∧
    (offset a.1 a.2 (roll [true,false]).pos).natAbs=11 := by
  decide +kernel

theorem triple (h : Joined s 3 q L R) : (R-L).natAbs=11 := by
  obtain ⟨i,j,B,e,g,f⟩ := at_three h.bridge
  obtain ⟨hi,hj,he⟩ := first_offsets _ e
  have hx := chart_offset (n:=2) h hi hj g
  rw [hx,f.pos]
  exact he

end LangtonsAnt.Bilateral.Hairpin.Plane

/-! ### HairpinCorners -/
/-!
# Three additional comparison sites

For a four-edge core the radius-four test alone allows false
positives with strip difference nine. The spots below are outside
the visited middle; both tails therefore see their initial bit
there without any intervening toggles.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Plane
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {n i j T : Nat} {q : Direction} {L R : Int} {B : Board}

def spots : List Point := [(4,-5),(-3,-6),(-2,-5)]
def sharpTest (i j : Nat) (a : Route) :=
  ∀ p ∈ spots, Near (0,0) (subPoint p a.pos) 7 →
    (canvas j .north).testBit (key 7 p)=true →
    (canvas i a.dir).testBit (key 7 (subPoint p a.pos))=true →
    (p ∈ fore j ↔ subPoint p a.pos ∈ film i a.dir)

instance (i j : Nat) (a : Route) : Decidable (sharpTest i j a) := by
  unfold sharpTest;infer_instance

theorem low_sites : ∀ p ∈ spots, Near (0,0) p 7 ∧ p.2< -4 := by decide

theorem out_of_range (B : Board) {p : Point} (hp : p.2< -4) (hn : n≤3) :
    (run (post B) n).board p=B p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have ht := (walk (post B) k).1
    have he : p≠(run (post B) k).pos := by
      intro e
      rw [e] at hp
      simp only [tax,post] at ht
      change (run ⟨B,(0,-1),.south⟩ k).pos.2< -4 at hp
      omega
    rw [run_succ]
    change flip (run (post B) k).board (run (post B) k).pos p=B p
    rw [flip_other _ he]
    exact ih (by omega)

theorem check_sites {a : Route} (hi : i<104) (hj : j<104) (h : Chart s 3 i j B)
    (ha : Course B a (run (post B) 3)) : sharpTest i j a := by
  intro p hp hq hj' hi'
  obtain ⟨hb,hy⟩ := low_sites p hp
  have e : B p=true ↔ p ∈ fore j :=
    (centered (d:=.north) hj rfl rfl).mp h.backward p ((canvas_bit hj _ hb).mp hj')
  have hv : live i (run (post B) 3).dir (subPoint p (run (post B) 3).pos) := by
    rw [ha.pos,ha.dir]
    exact (canvas_bit hi _ hq).mp hi'
  have f := (centered_at hi).mp h.forward p hv
  rw [ha.pos,ha.dir,out_of_range B hy (by decide : 3≤3)] at f
  exact e.symm.trans f

def triples : List (List Bool) :=
  [[false,false,false],[false,false,true],[false,true,false],[false,true,true],
   [true,false,false],[true,false,true],[true,true,false],[true,true,true]]

theorem choose_three (b : Bool) {w : List Bool} (hw : w ∈ words) (he : w.length=2) :
    b::w ∈ triples := by
  have hx : ∀ x : Bool, ∀ l ∈ words, l.length=2 → x::l ∈ triples := by decide
  exact hx b w hw he

theorem small_steps : ∀ w ∈ triples, Near (0,0) (roll w).pos 3 := by decide +kernel

theorem three_steps (B : Board) :
    ∃ w ∈ triples, Course B (roll w) (run (post B) 3) := by
  obtain ⟨w,hw,he,h⟩ := follow B 2 (by decide)
  let b := (run (post B) 2).board (roll w).pos
  exact ⟨b::w,choose_three b hw he,h.more (positions w hw)⟩

def Guard (i j : Nat) (a : Route) :=
  Matches i j a → sharpTest i j a → (offset i j a.pos).natAbs=11

instance (i j : Nat) (a : Route) : Decidable (Guard i j a) := by
  unfold Guard;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem guardsA : ∀ g ∈ (delays.take 11), ∀ k ∈ delays, ∀ w ∈ triples,
    Guard (104-g) (104-k) (roll w) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem guardsB : ∀ g ∈ (delays.drop 11), ∀ k ∈ delays, ∀ w ∈ triples,
    Guard (104-g) (104-k) (roll w) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem guards : ∀ g ∈ delays, ∀ k ∈ delays, ∀ w ∈ triples,
    Guard (104-g) (104-k) (roll w) := by
  intro g hg
  rw [← List.take_append_drop 11 delays,List.mem_append] at hg
  exact hg.elim (guardsA g) (guardsB g)

theorem four_core (h : Core s 4 q L R) : (R-L).natAbs=11 := by
  obtain ⟨g,hg,k,hk,B,hc⟩ := Core.phases (n:=3) h
  have hi : 104-g<104 := by have := range_check _ hg;omega
  have hj : 104-k<104 := by have := range_check _ hk;omega
  obtain ⟨w,hw,he⟩ := three_steps B
  have hm := comparison hi hj (small_steps w hw) hc.forward hc.backward hc.wind he
  rw [chart_offset (n:=3) h.joined hi hj hc,he.pos]
  exact guards g hg k hk w hw hm (check_sites hi hj hc he)

theorem small_total (h : Joined s T q L R) (ht : T≤4) : (R-L).natAbs=11 := by
  obtain ⟨a,b,t,hx,hc⟩ := trim h
  have := at_least_three hc.joined.bridge
  rcases (show t=3 ∨ t=4 by omega) with rfl|rfl
  · exact triple hc.joined
  · exact four_core hc

end LangtonsAnt.Bilateral.Hairpin.Plane

/-! ### HairpinNine -/
/-!
# Touching two of the eleven levels

The five-edge example returns to its origin after four moves.
There is no geodesic assumption on a bridge; this distinction
is essential to attaining a strip difference of nine.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Plane
open TimeReversal Onset Onset.Cost Plate

variable {s : State} {T i : Nat} {q : Direction} {L R : Int}

def Sight (c : FiniteState) (i : Nat) :=
  i<104 ∧
  (c.black.all (fun p => decide (Near (0,0) (subPoint p c.pos) 7 ∧
    ((canvas i c.dir).testBit (key 7 (subPoint p c.pos))=true →
      subPoint p c.pos ∈ film i c.dir))))=true ∧
  ((film i c.dir).all (fun p => decide (addPoint c.pos p ∈ c.black)))=true

instance (c : FiniteState) (i : Nat) : Decidable (Sight c i) := by
  unfold Sight;infer_instance

theorem sight {c : FiniteState} (h : Sight c i) : Cycle c.toState i := by
  apply (centered_at h.1).mpr
  intro p hp
  change decide (p ∈ c.black)=true ↔ subPoint p c.pos ∈ film i c.dir
  rw [decide_eq_true_iff]
  constructor
  · intro he
    obtain ⟨hx,hy⟩ := of_decide_eq_true (List.all_eq_true.mp h.2.1 p he)
    exact hy ((canvas_bit h.1 _ hx).mpr hp)
  · intro he
    have hh := of_decide_eq_true (List.all_eq_true.mp h.2.2 _ he)
    rwa [show addPoint c.pos (subPoint p c.pos)=p by
      apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega] at hh

def loop : FiniteState :=
  ⟨[(-5,-3),(-4,-3),(-4,-2),(-3,-3),(-3,-1),(-2,-4),(-2,-3),(-2,-2),
    (-2,-1),(-1,-4),(-1,-2),(0,-3),(0,-2),(1,0),(1,2),(2,-1),
    (2,1),(2,3),(3,-1),(3,3),(4,-1),(4,2),(5,-2),(5,-1),
    (5,0),(5,2),(6,-2),(6,1),(6,2),(6,3),(7,-1),(7,0)],(0,0),.east⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem sighted :
    Sight (reverseF loop) 3 ∧ Sight (loop.run 5) 49 ∧
    orient 3 (reverseF loop).dir=.east ∧ orient 49 (loop.run 5).dir=.east ∧
    measure .east (reverseF loop).pos-rank 3= -9 ∧
    measure .east (loop.run 5).pos-rank 49=0 ∧
    (loop.run 4).pos=loop.pos ∧ (loop.run 5).pos=(0,1) := by
  decide +kernel

theorem five : Joined loop.toState 5 .east (-9) 0 := by
  obtain ⟨a,b,l,r,hl,hr,_⟩ := sighted
  have hb := frame a.1 (sight a)
  have hf := frame b.1 (sight b)
  change Frame _ (orient 3 (reverseF loop).dir)
      (measure (orient 3 (reverseF loop).dir) (reverseF loop).pos-rank 3) at hb
  change Frame _ (orient 49 (loop.run 5).dir)
      (measure (orient 49 (loop.run 5).dir) (loop.run 5).pos-rank 49) at hf
  rw [l,hl,reverseF_correct] at hb
  rw [r,hr,FiniteState.toState_run] at hf
  exact ⟨hb,hf⟩

theorem five_core : Core loop.toState 5 .east (-9) 0 := by
  obtain ⟨a,b,t,he,h⟩ := trim five
  have ht : 5≤t := by
    apply Nat.le_of_not_gt
    intro hh
    have := small_total h.joined (by omega)
    omega
  have ha : a=0 := by omega
  have hf : t=5 := by omega
  subst a t
  exact h

theorem nine_iff :
    (∃ (s : State) (q : Direction) (L R : Int), FiniteSupport s.board ∧ Joined s T q L R ∧ (R-L).natAbs=9) ↔
      5≤T := by
  constructor
  · rintro ⟨s,d,H,J,_,h,e⟩
    apply Nat.le_of_not_gt
    intro ha
    have := small_total h (by omega)
    omega
  · intro ht
    have h : Witness loop.toState 5 .east (-9) 0 5 5 :=
      ⟨loop.finiteSupport,five,five_core.forward,five_core.backward⟩
    have g := h.after (T-5)
    rw [show 5+(T-5)=T by omega] at g
    exact ⟨_,_,_,_,g.finite,g.joined,by decide⟩

/-- Exact for all separations at least nine, with T arbitrary. -/
theorem gap_iff {D : Nat} (hD : 9≤D) :
    (∃ (s : State) (q : Direction) (L R : Int), FiniteSupport s.board ∧ Joined s T q L R ∧ (R-L).natAbs=D) ↔
      D%2=1 ∧ D≤top T ∧ (D=9 → 5≤T) := by
  by_cases he : D=9
  · subst D
    rw [nine_iff]
    unfold top
    omega
  by_cases hf : D=10
  · subst D
    constructor
    · rintro ⟨s,d,H,J,_,h,e⟩
      have := h.odd
      omega
    · intro h
      omega
  rw [large_gap (by omega : 11≤D)]
  omega

end LangtonsAnt.Bilateral.Hairpin.Plane
