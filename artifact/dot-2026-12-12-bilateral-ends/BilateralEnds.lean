import BilateralStreak

/-! ### BilateralShadow -/
/-!
# The complete set of queried sites is invariant in both directions

The bi-infinite orbit through a state is determined by reversibility.
Ink off its queried set is unchanged. In particular if every black
cell is queried somewhere on that orbit, the same is true seen from
any other instant, including from reverse time.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset Onset.Cost

def Scanned (s : State) (p : Point) := ∃ k, (run s k).pos=p

def Body (s : State) (p : Point) := Scanned s p ∨ Scanned (reverseC s) p

def Bare (s : State) := ∀ p, s.board p=true → Body s p

theorem current (s : State) : Scanned s s.pos := ⟨0,rfl⟩

theorem after_one (s : State) (n : Nat) : run (step s) n=run s (n+1) := by
  rw [Nat.add_comm,run_add]
  rfl

theorem scan_next (s : State) (p : Point) :
    Scanned s p ↔ s.pos=p ∨ Scanned (step s) p := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => exact Or.inl h
    | succ k => exact Or.inr ⟨k,by rwa [after_one]⟩
  · rintro (rfl|⟨k,h⟩)
    · exact current _
    · exact ⟨k+1,by rwa [after_one] at h⟩

theorem body_turn (s : State) (p : Point) : Body (reverseC s) p ↔ Body s p := by
  rw [Body,reverseC_involutive,Body,or_comm]

theorem body_next (s : State) (p : Point) : Body (step s) p ↔ Body s p := by
  rw [Body,scan_next (reverseC (step s)),step_reverseC_step,Body,scan_next s]
  change (Scanned (step s) p ∨ (step s).pos=p ∨ Scanned (reverseC s) p) ↔ _
  constructor
  · rintro (h|rfl|h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inr (current _))
    · exact Or.inr h
  · rintro ((rfl|h)|h)
    · exact Or.inr (Or.inr (current (reverseC s)))
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem body_run (s : State) (n : Nat) (p : Point) : Body (run s n) p ↔ Body s p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,body_next,ih]

theorem past_color {s : State} {p : Point} (h : ¬Body s p) :
    (reverseC s).board p=s.board p :=
  flip_other s.board (p:=s.pos) (fun e => h (Or.inl ⟨0,e.symm⟩))

theorem future_color {s : State} {p : Point} (h : ¬Body s p) (n : Nat) :
    (run s n).board p=s.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : p≠(run s n).pos := fun e => h (Or.inl ⟨n,e.symm⟩)
    change flip (run s n).board (run s n).pos p=_
    rwa [flip_other _ he]

theorem Bare.far {s : State} (h : Bare s) (n : Nat) : Bare (reverseC (run s n)) := by
  intro p hp
  rw [body_turn,body_run]
  apply Classical.byContradiction
  intro hn
  have hf : ¬Body (run s n) p := fun he => hn ((body_run s n p).mp he)
  rw [past_color hf,future_color hn] at hp
  exact hn (h p hp)

theorem world_full (d : Direction) (q p : Point) : ∃ x, world d q x=p :=
  ⟨rotatePoint (inverseRotation d) (subPoint p q),by
    rw [world,inverse_rotatePoint,addPoint_subPoint]⟩

theorem posed_scan (s : State) (d : Direction) (q p : Point) :
    Scanned (pose d q s) (world d q p) ↔ Scanned s p := by
  constructor
  · rintro ⟨k,h⟩
    rw [pose_run] at h
    exact ⟨k,(world_iso d q).injects h⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [pose_run];exact congrArg (world d q) h⟩

theorem posed_body (s : State) (d : Direction) (q p : Point) :
    Body (pose d q s) (world d q p) ↔ Body s p := by
  simp only [Body,reverse_pose,posed_scan]

theorem posed_bare (s : State) (d : Direction) (q : Point) :
    Bare (pose d q s) ↔ Bare s := by
  constructor
  · intro h p hp
    apply (posed_body s d q p).mp
    exact h _ (by rwa [world_board])
  · intro h p hp
    obtain ⟨x,rfl⟩ := world_full d q p
    rw [world_board] at hp
    exact (posed_body _ _ _ _).mpr (h x hp)

end LangtonsAnt.Bilateral

/-! ### BilateralBare -/
/-!
# Minimal complete boards in a simultaneous pair

A stream fixes precisely its live set. The union of the two live
sets is the full orbit body in the normalized frame. Therefore a
bare simultaneous state equals the joint seed up to a rigid pose.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset Onset.Cost

variable {s : State} {i j : Nat} {B : Board} {d : Direction}

theorem scanned_live (hi : i<104) (h : Cycle s i)
    (hp : s.pos=(0,0)) (hd : s.dir=d) (p : Point) :
    Scanned s p ↔ live i d p := by
  let a := inverseRotation (orient i d)
  let r := pose a (dial i) s
  have hx : r.pos=(run guide i).pos := by
    change addPoint (dial i) (rotatePoint a s.pos)=_
    rw [hp,rotatePoint_zero,addPoint_zero,dial_eq hi]
  have hy : r.dir=(run guide i).dir := by
    change rotateDir a s.dir=_
    rw [hd,← orient_correct i d,rotateDir_inverse]
    exact (facing_check ⟨i,hi⟩).symm
  have hr : Cycle r i := h.pose_cycle _ _
  have hg : Cycle (run guide i) i := by
    intro k
    rw [read_after]
    exact highwaySeed_exact_reads _
  rw [← posed_scan s a (dial i) p]
  change Scanned r (original i d p) ↔ Active i (original i d p)
  have e (k : Nat) : (run r k).pos=(run guide (i+k)).pos := by
    rw [run_add]
    exact (hr.same_pose hg hx hy k).1
  simp only [Scanned,Active,e]

theorem twin_body (hi : i<104) (hj : j<104) (h : Twin (start B) i j) (p : Point) :
    Body (start B) p ↔ live i .north p ∨ live j (incoming i) p := by
  have hd : (reverseC (start B)).dir=incoming i := by
    have he : B (0,0)=certifiedColor i := h.1 0
    simp only [start,reverseC,incoming,he]
  rw [Body,scanned_live (d:=.north) hi h.1 rfl rfl,
    scanned_live hj h.2 rfl hd]

theorem prescribed_black (hi : i<104) (hj : j<104) (h : Twin (start B) i j) (p : Point) :
    p ∈ joint i j ↔ Body (start B) p ∧ B p=true := by
  constructor
  · intro hp
    refine ⟨(twin_body hi hj h p).mpr ?_,(no_conflict hi hj h).2 _ hp⟩
    rcases (join_mem _ _ _).mp hp with he|he
    · exact Or.inl (film_active hi he)
    · exact Or.inr (aft_active hj he)
  · rintro ⟨hp,hb⟩
    have a := (twin_iff hi hj).mp h
    apply (join_mem _ _ _).mpr
    rcases (twin_body hi hj h p).mp hp with he|he
    · exact Or.inl ((a.1 p he).mp hb)
    · exact Or.inr ((a.2 p he).mp hb)

theorem bare_seed (hi : i<104) (hj : j<104) (h : Safe i j) :
    Bare (pairSeed i j).toState := by
  let B := fun p => decide (p ∈ joint i j)
  have ht : Twin (start B) i j := no_extra hi hj h
  intro p hp
  exact ((prescribed_black hi hj ht p).mp (of_decide_eq_true hp)).1

theorem complete_frame (hi : i<104) (hj : j<104) (h : Twin s i j) (hb : Bare s) :
    s=pose s.dir s.pos (pairSeed i j).toState := by
  obtain ⟨B,he⟩ := canonical_frame s
  have ht : Twin (start B) i j := (posed_twin _ s.dir s.pos _ _).mp
    (Eq.mp (congrArg (fun t => Twin t i j) he) h)
  have hr : Bare (start B) := (posed_bare _ s.dir s.pos).mp
    (Eq.mp (congrArg Bare he) hb)
  have eq : B=(pairSeed i j).toState.board := by
    funext p
    change B p=decide (p ∈ joint i j)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,prescribed_black hi hj ht]
    exact ⟨fun hp => ⟨hr p hp,hp⟩,And.right⟩
  exact he.trans (congrArg (pose s.dir s.pos) (congrArg start eq))

theorem bare_fit {m r : Nat} (hi : i<104) (hj : j<104)
    (h : Twin s i j) (hb : Bare s) (hc : Within (joint i j) (0,0) m r) :
    Fits s m r := by
  let d := s.dir
  let q := s.pos
  have he : s=pose d q (pairSeed i j).toState := complete_frame hi hj h hb
  have ep : s.pos=world d q (0,0) := congrArg State.pos he
  refine ⟨(joint i j).map (world d q),⟨by rw [List.length_map];exact hc.1,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    rw [ep]
    exact ((world_iso d q).near _ _ _).mpr (hc.2 x hx)
  · intro p hp
    obtain ⟨x,rfl⟩ := world_full d q p
    rw [he,world_board] at hp
    exact List.mem_map.mpr ⟨x,of_decide_eq_true hp,rfl⟩

end LangtonsAnt.Bilateral

/-! ### BilateralEnds -/
/-!
# Sharp simultaneous budgets at both ends of an encounter

The second budget is for the reversed state after n moves, not the
unaltered forward board at that instant. The same left joint seed
attains all four minima. No arbitrary compatibility or minimization
over two independently chosen boards remains.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset Onset.Cost

def TwinSpec (i j n m r M R : Nat) :=
  Safe i j ∧ n≤27 ∧ Streak i j n ∧
  Within (joint i j) (0,0) m r ∧
  Within (joint ((j+104-n)%104) ((i+n)%104)) (0,0) M R

instance (i j n m r M R : Nat) : Decidable (TwinSpec i j n m r M R) := by
  unfold TwinSpec Within;infer_instance

variable {s : State} {i j n : Nat}

theorem at_end (hi : i<104) (hj : j<104) (h : Twin s i j) (ha : Overlap s n) :
    Twin (reverseC (run s n)) ((j+104-n)%104) ((i+n)%104) := by
  obtain ⟨hn,hs⟩ := (connected hi hj h n).mp ha
  refine ⟨reverse_suffix h.1 h.2 hn hs,?_⟩
  rw [reverseC_involutive]
  apply Cycle.short
  intro k
  rw [read_after,h.1,Nat.add_assoc]

theorem reflected_seed (hi : i<104) (hj : j<104)
    (h : Safe i j) (hn : n≤27) (hs : Streak i j n) :
    let s := reverseC (run (pairSeed i j).toState n)
    s=pose s.dir s.pos (pairSeed ((j+104-n)%104) ((i+n)%104)).toState := by
  have ht := no_extra hi hj h
  have ha := (connected hi hj ht n).mpr ⟨hn,hs⟩
  exact complete_frame (by omega) (by omega) (at_end hi hj ht ha) ((bare_seed hi hj h).far n)

theorem two_ends (hi : i<104) (hj : j<104) (n m r M R : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Twin s i j ∧ Overlap s n ∧
      Fits s m r ∧ Fits (reverseC (run s n)) M R) ↔
      TwinSpec i j n m r M R := by
  constructor
  · rintro ⟨s,_,ht,ha,hf,hb⟩
    obtain ⟨hn,hs⟩ := (connected hi hj ht n).mp ha
    have h' := at_end hi hj ht ha
    exact ⟨allowed hi hj ht,hn,hs,lower hi hj ht hf,lower (by omega) (by omega) h' hb⟩
  · rintro ⟨h,hn,hs,hf,hb⟩
    have ht := no_extra hi hj h
    have ha := (connected hi hj ht n).mpr ⟨hn,hs⟩
    have hx := bare_seed hi hj h
    exact ⟨_,(pairSeed i j).finiteSupport,ht,ha,bare_fit hi hj ht hx hf,
      bare_fit (by omega) (by omega) (at_end hi hj ht ha) (hx.far n) hb⟩

def pair_test (n m r M R : Nat) :=
  ∃ i j : Fin 104, TwinSpec i.val j.val n m r M R

instance (n m r M R : Nat) : Decidable (pair_test n m r M R) := by
  unfold pair_test;infer_instance

theorem any_ends (n m r M R : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Overlap s n ∧ Fits s m r ∧
      Fits (reverseC (run s n)) M R) ↔ pair_test n m r M R := by
  constructor
  · rintro ⟨s,hf,h,a,b⟩
    obtain ⟨i,j,hi,hj,ht⟩ := encounter h
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,(two_ends hi hj n m r M R).mp ⟨s,hf,ht,h,a,b⟩⟩
  · rintro ⟨i,j,h⟩
    obtain ⟨s,hf,_,ha,hb,hc⟩ := (two_ends i.isLt j.isLt n m r M R).mpr h
    exact ⟨s,hf,ha,hb,hc⟩

end LangtonsAnt.Bilateral
