import ActiveMirror

/-!
# Attach both reference paths to actual selected snapshots

The moving frame first centers and turns the snapshot's own heading
to north. The seed frame then places its origin x with heading d in
that moving frame. The comparison state is independent of n.
-/
namespace LangtonsAnt.Bilateral.Active.Sweep
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost Mirror

variable {s r u : State} {p q x : Point} {d f : Direction}
  {a b i j n k t m R N : Nat} {c : Patch s k}

def history (r : State) (a : Nat) (d : Direction) (x : Point) :=
  normalize d x (run r a)

theorem first_time (b : Nat) : 104*(b+13)+49=phase49Time b := by
  unfold phase49Time trailFlipTime
  omega

structure Launch (c : Patch s k) (a : Nat) (d : Direction) (x : Point) (n b : Nat) : Prop where
  frame : EntryAt c.core a d x
  sel : c.sel n
  marker : c.extra n=(fun p => decide (p=Exception.point d x (b+13)))
  contact : FirstContact (c.extra n) c.core (a+phase49Time b)
  split : Break c.core (snap s n) (a+phase49Time b)

theorem many (hr : Ray c a d x) (B R : Nat) : ∃ T, ∀ n, T≤n → c.sel n →
    ∃ b, B≤b ∧ Launch c a d x n b ∧ ¬Near (0,0) (Exception.point d x (b+13)) R := by
  obtain ⟨T,ht⟩ := hr.2 (B+13) R
  refine ⟨T,?_⟩
  intro n hn hs
  obtain ⟨m,_,hh,he,hc,hg,hf⟩ := ht n hn hs
  obtain ⟨b,rfl⟩ : ∃ b, m=b+13 := ⟨m-13,by omega⟩
  rw [first_time] at hc hg
  exact ⟨b,by omega,⟨hr.1,hs,he,hc,hg⟩,hf⟩

theorem after (hp : Path s r) (i : Nat) : Path (run s i) (run r i) := by
  intro j
  rw [← run_add,← run_add]
  exact hp (i+j)

theorem Launch.deck (h : Launch c a d x n b) :
    Path (run (snap s n) (a+phase49Time b))
      (pose d x (flip49 (history c.core a d x) b)) := by
  have hp := after (c.erased h.sel) (a+phase49Time b)
  have hm := h.contact.1
  rw [h.marker] at hm
  have he : (run c.core (a+phase49Time b)).pos=Exception.point d x (b+13) :=
    of_decide_eq_true hm
  have ho : c.extra n=(fun p => decide (p=(run c.core (a+phase49Time b)).pos)) := by
    rw [he]
    exact h.marker
  have hh : run c.core (a+phase49Time b) =
      pose d x (run (history c.core a d x) (phase49Time b)) := by
    rw [history,← pose_run,pose_normalize,run_add]
  rw [firstContact_state h.contact,ho,← flipCell_eq_perturb,hh,flipCell_pose] at hp
  unfold flip49
  exact hp

theorem Launch.no_recovery (h : Launch c a d x n b) (hs : ¬Moves s) :
    ¬EventuallyStandard (flip49 (history c.core a d x) b) := by
  intro he
  have hr : EventuallyStandard (snap s n) := (h.deck.eventual.mpr (he.pose d x)).of_run
  have hu := hr.pose (run s n).dir (run s n).pos
  rw [snap,placed] at hu
  exact hs (moves_of_standard hu.of_run)

theorem Launch.pose (h : Launch c a d x n b) (j : Nat) :
    (run (snap s n) (a+phase49Time b+j)).pos =
      world d x (run (flip49 (history c.core a d x) b) j).pos ∧
    (run (snap s n) (a+phase49Time b+j)).dir =
      rotateDir d (run (flip49 (history c.core a d x) b) j).dir := by
  have hh := h.deck j
  rw [pose_run,← run_add] at hh
  exact hh

theorem Launch.read (h : Launch c a d x n b) (j : Nat) :
    readColor (snap s n) (a+phase49Time b+j) =
      readColor (flip49 (history c.core a d x) b) j := by
  rw [← read_after,h.deck.read,LangtonsAnt.pose,translate_readColor,rotate_readColor]

theorem arrivals (hr : Ray c a d x) (hs : ¬Moves s) :
    ∃ b t q f, ∀ m, Arrival (history c.core a d x) (b+m) (t+104*m) q f := by
  apply Mirror.common hr.1
  intro B
  obtain ⟨T,ht⟩ := many hr B 0
  obtain ⟨n,hn,hc⟩ := c.often T
  obtain ⟨b,hb,hg,_⟩ := ht n hn hc
  exact ⟨b,hb,hg.no_recovery hs⟩

end LangtonsAnt.Bilateral.Active.Sweep

/-!
# Two translated stretches and a genuine hit on an old black site
-/
namespace LangtonsAnt.Bilateral.Active.Sweep
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost Mirror

variable {s r u : State} {p q x : Point} {d f : Direction}
  {a b i j n k t m R N : Nat} {c : Patch s k}

structure Trip (c : Patch s k) (a : Nat) (d : Direction) (x : Point)
    (n b t : Nat) (q : Point) (f : Direction) : Prop where
  launch : Launch c a d x n b
  back : Arrival (history c.core a d x) b t q f

namespace Trip

variable (h : Trip c a d x n b t q f)
include h

theorem outward (hj : j≤phase49Time b) :
    (run (snap s n) (a+j)).pos=world d x (run highwaySeed.toState j).pos :=
  ((h.launch.split.pose _ (by omega : a+j≤a+phase49Time b)).1.symm).trans
    (locate h.launch.frame j)

theorem inward (hj : j≤t) :
    (run (snap s n) (a+phase49Time b+j)).pos =
      world d x (addPoint (offset (-2,-2) b) (run trailStart j).pos) := by
  rw [(h.launch.pose j).1,← (h.back.cut.pose j hj).1,location]

theorem outbound (hj : j<phase49Time b) :
    readColor s (n+(a+j))=standardColor j := by
  rw [← snap_read,← h.launch.split.reads _ (show a+j<a+phase49Time b by omega),
    h.launch.frame.standard.2]

theorem bend : standardColor (phase49Time b)=false ∧
    readColor s (n+(a+phase49Time b))=true := by
  exact ⟨(h.launch.frame.standard.2 (phase49Time b)).symm.trans h.launch.split.white,
    (snap_read s n (a+phase49Time b)).symm.trans h.launch.split.black⟩

theorem inbound (hj : trailDelay+j<t) :
    readColor s (n+(a+phase49Time b+(trailDelay+j)))=standardColor j := by
  rw [← snap_read,h.launch.read,h.back.stretch hj]

theorem endpoint :
    (run (snap s n) (a+phase49Time b+t)).pos=world d x q ∧
    (run (snap s n) (a+phase49Time b+t)).dir=rotateDir d f ∧
    readColor s (n+(a+phase49Time b+t))=true := by
  rw [(h.launch.pose t).1,(h.launch.pose t).2,h.back.pos,h.back.dir,
    ← snap_read,h.launch.read,h.back.cut.black]
  exact ⟨rfl,rfl,rfl⟩

theorem original :
    (run s (n+(a+phase49Time b+t))).pos=absolute (run s n) (world d x q) := by
  rw [run_add s n,at_step (run s n)]
  exact congrArg (absolute (run s n)) h.endpoint.1

theorem fresh :
    world d x q ∉ visits (run (snap s n) a) (phase49Time b+t) := by
  intro he
  obtain ⟨j,hj,hh⟩ := visit_iff.mp he
  rw [← run_add] at hh
  by_cases hg : j≤phase49Time b
  · rw [h.outward hg] at hh
    have heq := (world_iso d x).injects hh
    have hv := seed_run_weight j
    rw [heq] at hv
    exact (Int.not_lt.mpr hv) h.back.side.1
  · obtain ⟨i,hi,rfl⟩ : ∃ i, i<t ∧ j=phase49Time b+i :=
      ⟨j-phase49Time b,by omega,by omega⟩
    rw [← Nat.add_assoc,(h.launch.pose i).1] at hh
    exact h.back.new (visit_iff.mpr ⟨i,hi,(world_iso d x).injects hh⟩)

/-- The residual is black in the actual snapshot at the reference
entrance and is queried, not merely a mark on a comparison board. -/
theorem resident : Used (run (snap s n) a) (world d x q) := by
  have hp : (run (run (snap s n) a) (phase49Time b+t)).pos=world d x q := by
    rw [← run_add,← Nat.add_assoc,h.endpoint.1]
  have hr : readColor (run (snap s n) a) (phase49Time b+t)=true := by
    rw [read_after,← Nat.add_assoc,snap_read,h.endpoint.2.2]
  rw [readColor,hp,unchanged h.fresh] at hr
  exact ⟨⟨_,hp⟩,hr⟩

end Trip

end LangtonsAnt.Bilateral.Active.Sweep

/-!
# Consequences along the same cofinal selection

The base constants and relative endpoints are fixed, while each
selected snapshot has its own extra depth. The excursion is not a
claim of a loop at one absolute coordinate.
-/
namespace LangtonsAnt.Bilateral.Active.Sweep
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost Mirror

variable {s r u : State} {p q x : Point} {d f : Direction}
  {a b i j n k t m R N : Nat} {c : Patch s k}

theorem time (a b t m : Nat) :
    a+phase49Time (b+m)+(t+104*m)=a+phase49Time b+t+208*m := by
  unfold phase49Time
  omega

def Deep (c : Patch s k) (a : Nat) (d : Direction) (x : Point) :=
  ∃ b t q f, trailDelay≤t ∧
    (0<weight q ∧ (history c.core a d x).board q=true) ∧
    (68≤trailCross q ∧ trailCross q≤78) ∧
    ∀ B R : Nat, ∃ T, ∀ n, T≤n → c.sel n → ∃ m, B≤m ∧
      Trip c a d x n (b+m) (t+104*m) q f ∧
      ¬Near (0,0) (Exception.point d x (b+m+13)) R

theorem deep (hr : Ray c a d x) (h : ¬Moves s) : Deep c a d x := by
  obtain ⟨b,t,q,f,ha⟩ := arrivals hr h
  have hz : Arrival (history c.core a d x) b t q f := by
    simpa only [Nat.mul_zero,Nat.add_zero] using ha 0
  refine ⟨b,t,q,f,hz.late,hz.side,hz.lane,?_⟩
  intro B R
  obtain ⟨T,ht⟩ := many hr (b+B) R
  refine ⟨T,?_⟩
  intro n hn hs
  obtain ⟨i,hi,hl,hf⟩ := ht n hn hs
  obtain ⟨m,rfl⟩ : ∃ m, i=b+m := ⟨i-b,by omega⟩
  exact ⟨m,by omega,⟨hl,ha m⟩,hf⟩

theorem Deep.fixed (hd : Deep c a d x) :
    ∃ e p f, ∀ B : Nat, ∃ T, ∀ n, T≤n → c.sel n →
      ∃ m, B≤m ∧ Used (run (snap s n) a) p ∧
        (run (snap s n) (e+208*m)).pos=p ∧
        (run (snap s n) (e+208*m)).dir=f ∧ readColor s (n+(e+208*m))=true := by
  obtain ⟨b,t,q,f,_,_,_,hh⟩ := hd
  refine ⟨a+phase49Time b+t,world d x q,rotateDir d f,?_⟩
  intro B
  obtain ⟨T,ht⟩ := hh B 0
  refine ⟨T,?_⟩
  intro n hn hs
  obtain ⟨m,hm,hg,_⟩ := ht n hn hs
  exact ⟨m,hm,hg.resident,by rw [← time];exact hg.endpoint⟩

theorem Deep.words (hd : Deep c a d x) (L H : Nat) :
    ∃ n i j, L≤n ∧ H≤i ∧ H≤j ∧
      (∀ z, z<i → readColor s (n+(a+z))=standardColor z) ∧
      standardColor i=false ∧ readColor s (n+(a+i))=true ∧
      (∀ z, z<j → readColor s (n+(a+i+(trailDelay+z)))=standardColor z) ∧
      standardColor j=false ∧ readColor s (n+(a+i+(trailDelay+j)))=true := by
  obtain ⟨b,t,q,f,hh,_,_,ha⟩ := hd
  obtain ⟨T,ht⟩ := ha H 0
  obtain ⟨n,hn,hs⟩ := c.often (L+T)
  obtain ⟨m,hm,hg,_⟩ := ht n (by omega) hs
  let j := t+104*m-trailDelay
  have he : trailDelay+j=t+104*m := by unfold j;omega
  refine ⟨n,phase49Time (b+m),j,by omega,by unfold phase49Time;omega,
    by unfold j;omega,fun _ hz => hg.outbound hz,hg.bend.1,hg.bend.2,?_,?_,?_⟩
  · intro z hz
    exact hg.inbound (by omega)
  · rw [← (Mirror.standard (b+m)).2,he]
    exact hg.back.cut.white
  · rw [he]
    exact hg.endpoint.2.2

theorem alternative (h : ¬Moves s) (hm : Often (fun r => Cap r k) s) (hf : Floor k) :
    ∃ c : Patch s k, EventuallyStandard c.core ∧
      (c.marks.length+2≤k ∨
       (c.marks.length+1=k ∧ ∃ a d x, Deep c a d x)) := by
  obtain ⟨c,he,hh⟩ := Exception.cofinal h hm hf
  refine ⟨c,he,?_⟩
  rcases hh with hx|⟨hx,a,d,x,hr⟩
  · exact Or.inl hx
  · exact Or.inr ⟨hx,a,d,x,deep hr h⟩

theorem clear_lane (h : ¬Moves s) (ha : EntryAt c.core a d x)
    (hw : ∀ p, 0<weight p → 68≤trailCross p → trailCross p≤78 →
      (history c.core a d x).board p=false) :
    c.marks.length+2≤k := by
  apply Nat.le_of_not_gt
  intro hx
  obtain ⟨_,_,q,_,_,⟨hq,hb⟩,⟨hl,hu⟩,_⟩ :=
    deep (ray_of_entry c ha (by omega) h) h
  rw [hw q hq hl hu] at hb
  contradiction

end LangtonsAnt.Bilateral.Active.Sweep
