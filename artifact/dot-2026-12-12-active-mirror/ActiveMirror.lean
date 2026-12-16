import ActiveException

/-!
# The old side of a mature phase-49 flip

All positions in this section are in the one common seed-entry frame.
A hit on an old mark is forced for a nonstandard flipped trajectory;
the reference trajectory is used only until that first hit.
-/
namespace LangtonsAnt.Bilateral.Active.Mirror
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost

variable {s r u : State} {p q x : Point} {d : Direction}
  {a i j n k t m R N : Nat} {mask : Board}

def old (u : State) (p : Point) := if 0<weight p then u.board p else false

def ref (k : Nat) := flip49 highwaySeed.toState k

theorem old_iff (u : State) (p : Point) :
    old u p=true ↔ 0<weight p ∧ u.board p=true := by
  by_cases hp : 0<weight p <;> simp [old,hp]

theorem cold (u : State) (hp : weight p≤0) : old u p=false := by
  simp [old,Int.not_lt.mpr hp]

theorem archive (h : AgreesBelow 0 u highwaySeed.toState) :
    u=perturb (old u) highwaySeed.toState := by
  have hb : u.board=(perturb (old u) highwaySeed.toState).board := by
    funext p
    change u.board p=(highwaySeed.toState.board p ^^ old u p)
    by_cases he : 0<weight p
    · have hw : highwaySeed.toState.board p=false := seed_run_board_high he 0
      rw [hw,Bool.false_xor,old,ite_eq_left he]
    · rw [cold u (by omega : weight p≤0),Bool.xor_false]
      exact h.board p (by omega)
  have ext (a b : State) (he : a.board=b.board) (hp : a.pos=b.pos) (hd : a.dir=b.dir) :
      a=b := by
    cases a
    cases b
    simp only at he hp hd
    subst he;subst hp;subst hd
    rfl
  exact ext _ _ hb h.pos h.dir

theorem loaded (h : AgreesBelow 0 u highwaySeed.toState) (k : Nat) :
    flip49 u k=perturb (old u) (ref k) := by
  have hs (j : Nat) : old u (run highwaySeed.toState j).pos=false :=
    cold _ (seed_run_weight j)
  have he : run u (phase49Time k) =
      perturb (old u) (run highwaySeed.toState (phase49Time k)) :=
    (congrArg (fun r => run r (phase49Time k)) (archive h)).trans
      (run_perturb_avoids _ _ _ (fun j _ => hs j))
  unfold ref flip49
  have hp : ∀ (mask : Board) (Y : State), (perturb mask Y).pos=Y.pos := fun _ _ => rfl
  rw [he,hp,flipCell_perturb _ _ _ (hs (phase49Time k))]

theorem reference (k : Nat) : Path (ref k) (ref49 k) :=
  fun j => ⟨(flip49_seed_ref_run k j).pos,(flip49_seed_ref_run k j).dir⟩

theorem intercept (h : AgreesBelow 0 u highwaySeed.toState)
    (hb : ¬EventuallyStandard (flip49 u k)) :
    ∃ t, FirstContact (old u) (ref k) t := by
  rcases firstContact_or_never (old u) (ref k) with ht|ht
  · exact ht
  apply False.elim
  apply hb
  rw [loaded h k]
  exact ⟨trailDelay,(2,2),diagonal_rotated_southwest .south,
    perturb_standard_of_avoids
      (phase_forty_nine_recovers (TrailAgreement.refl 0 _) k) ht⟩

theorem off (hp : 0<weight p) (k : Nat) : (ref k).board p=false := by
  have he : p≠(run highwaySeed.toState (phase49Time k)).pos := by
    intro e
    rw [e] at hp
    exact (Int.not_lt.mpr (seed_run_weight _)) hp
  rw [ref,flip49,flipCell_board_ne he,seed_run_board_high hp]

theorem cross (hc : FirstContact mask r t) (hw : r.board (run r t).pos=false) :
    Break r (perturb mask r) t := by
  have he := firstContact_reads hc
  have hr (j : Nat) (hj : j<t) := (he.2 j hj).symm
  have hp := prefix_pose (s:=r) (r:=perturb mask r) (N:=t) rfl rfl hr
  have hf : (run r t).pos ∉ visits r t := by
    intro hg
    obtain ⟨j,hj,hq⟩ := visit_iff.mp hg
    have hh := hc.2 j hj
    rw [hq,hc.1] at hh
    contradiction
  have hh : readColor r t=false := by rw [readColor,unchanged hf,hw]
  refine ⟨hp,hr,hf,?_,hh,?_,firstContact_opposite_direction hc⟩
  · intro hg
    obtain ⟨j,hj,hq⟩ := visit_iff.mp hg
    exact hf (visit_iff.mpr ⟨j,hj,(hp j (by omega)).1.trans
      (hq.trans (hp t (Nat.le_refl _)).1.symm)⟩)
  · rw [he.1,hh] <;> rfl

theorem capture (h : AgreesBelow 0 u highwaySeed.toState)
    (hc : FirstContact (old u) (ref k) t) :
    Break (ref k) (flip49 u k) t := by
  rw [loaded h k]
  exact cross hc (off ((old_iff _ _).mp hc.1).1 k)

end LangtonsAnt.Bilateral.Active.Mirror

/-!
# Alignment of the returning northeast stretch

Both the time of the outward phase-49 flip and the length of the
return stretch grow by 104 when the depth grows by one. Nothing is
assumed about the path after it hits the old side.
-/
namespace LangtonsAnt.Bilateral.Active.Mirror
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost

variable {s r u : State} {p q x : Point} {d : Direction}
  {a i j n k t m R N : Nat} {mask : Board}

theorem location (k j : Nat) :
    (run (ref k) j).pos=addPoint (offset (-2,-2) k) (run trailStart j).pos := by
  rw [((reference k) j).1,ref49,translate_run] <;> rfl

theorem direction (k j : Nat) :
    (run (ref k) j).dir=(run trailStart j).dir := by
  rw [((reference k) j).2,ref49,translate_run] <;> rfl

theorem tail (k j : Nat) :
    readColor (ref k) (trailDelay+j)=standardColor j := by
  rw [(reference k).read,ref49,translate_readColor,trail_standard.2]

theorem returns (k j : Nat) :
    68≤trailCross (run (ref k) (trailDelay+j)).pos ∧
    trailCross (run (ref k) (trailDelay+j)).pos≤78 := by
  have hs := trail_seed_run_strip j
  rw [location,trail_tail_pos,trailCross_offset]
  simp only [TrailStrip,trailCross] at hs ⊢
  omega

theorem early_tail (k j i : Nat) (hi : i<104) (hj : j+3≤k) :
    weight (run (ref k) (trailDelay+(104*j+i))).pos≤0 := by
  have hs := cycle_weight_check ⟨i,hi⟩
  rw [location,trail_tail_pos,seed_pos_decomp j i hi,southwest_offset]
  simp only [weight,addPoint] at hs ⊢
  omega

def Clear (K : Nat) := ∀ k, K≤k → ∀ j, j<trailDelay+104*(k-K) →
  weight (run (ref k) j).pos≤0

theorem clear : ∃ K, Clear K := by
  obtain ⟨R,hr⟩ := enclosed (visits trailStart trailDelay)
  refine ⟨R+3,?_⟩
  intro k hk j hj
  by_cases he : j<trailDelay
  · have hh := hr _ (visit_iff.mpr ⟨j,he,rfl⟩)
    rw [location,southwest_offset]
    simp only [Near,weight,addPoint] at hh ⊢
    omega
  · obtain ⟨b,i,hi,rfl⟩ : ∃ b i, i<104 ∧ j=trailDelay+(104*b+i) :=
      ⟨(j-trailDelay)/104,(j-trailDelay)%104,by omega,by omega⟩
    apply early_tail _ _ _ hi
    omega

theorem aligned (ht : trailDelay≤t) (k m : Nat) :
    (run (ref (k+m)) (t+104*m)).pos=(run (ref k) t).pos ∧
    (run (ref (k+m)) (t+104*m)).dir=(run (ref k) t).dir := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hg := trail_standard.1 (t+104*m) (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc t (104*m) 104]
    rw [location,location,direction,direction] at ih ⊢
    rw [hg.1,hg.2]
    refine ⟨?_,ih.2⟩
    rw [← ih.1]
    apply Prod.ext <;> simp only [southwest_offset,addPoint] <;> omega

variable {K : Nat}

theorem deadline (he : Clear K) (hk : K≤k)
    (hc : FirstContact (old u) (ref k) t) : trailDelay+104*(k-K)≤t := by
  have hp := ((old_iff _ _).mp hc.1).1
  exact Nat.le_of_not_gt (fun ht => (Int.not_lt.mpr (he k hk t ht)) hp)

theorem translate_hit (he : Clear K) (hk : K≤k)
    (hc : FirstContact (old u) (ref k) t) (m : Nat) :
    FirstContact (old u) (ref (k+m)) (t+104*m) := by
  have ht := deadline he hk hc
  constructor
  · rw [(aligned (by omega : trailDelay≤t) k m).1]
    exact hc.1
  intro j hj
  by_cases hv : j<trailDelay+104*m
  · exact cold _ (he (k+m) (by omega) j (by omega))
  obtain ⟨i,hi,rfl⟩ : ∃ i, trailDelay≤i ∧ j=i+104*m :=
    ⟨j-104*m,by omega,by omega⟩
  rw [(aligned hi k m).1]
  exact hc.2 i (by omega)

end LangtonsAnt.Bilateral.Active.Mirror

/-!
# One common old endpoint for all sufficiently deep flips

Only the part before the first old-side contact is controlled. In
particular we do not propagate recovery through that contact.
-/
namespace LangtonsAnt.Bilateral.Active.Mirror
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost

variable {s r u : State} {p q x : Point} {d : Direction}
  {a i j n k t m R N : Nat} {mask : Board}

theorem standard (k : Nat) : StandardHighwayFrom (ref k) trailDelay (2,2) :=
  phase_forty_nine_recovers (TrailAgreement.refl 0 _) k

structure Arrival (u : State) (k t : Nat) (q : Point) (d : Direction) : Prop where
  late : trailDelay≤t
  side : 0<weight q ∧ u.board q=true
  lane : 68≤trailCross q ∧ trailCross q≤78
  first : FirstContact (old u) (ref k) t
  cut : Break (ref k) (flip49 u k) t
  pos : (run (flip49 u k) t).pos=q
  dir : (run (flip49 u k) t).dir=d

theorem Arrival.new (h : Arrival u k t q d) :
    q ∉ visits (flip49 u k) t := by rw [← h.pos];exact h.cut.other

theorem Arrival.stretch (h : Arrival u k t q d)
    (hj : trailDelay+j<t) :
    readColor (flip49 u k) (trailDelay+j)=standardColor j :=
  (h.cut.reads _ hj).symm.trans ((standard k).2 j)

theorem Arrival.drift (h : Arrival u k t q d)
    (hj : trailDelay≤j) (ht : j+104≤t) :
    (run (flip49 u k) (j+104)).pos=addPoint (run (flip49 u k) j).pos (2,2) ∧
    (run (flip49 u k) (j+104)).dir=(run (flip49 u k) j).dir := by
  obtain ⟨p₀,d₀⟩ := h.cut.pose j (by omega)
  obtain ⟨p₁,d₁⟩ := h.cut.pose (j+104) ht
  rw [← p₀,← d₀,← p₁,← d₁]
  exact (standard k).1 j hj

theorem arrived (h : AgreesBelow 0 u highwaySeed.toState)
    (he : Clear N) (hk : N≤k) (hc : FirstContact (old u) (ref k) t) (m : Nat) :
    Arrival u (k+m) (t+104*m) (run (ref k) t).pos (run (ref k) t).dir := by
  have ht : trailDelay≤t := by have := deadline he hk hc;omega
  have ha := translate_hit he hk hc m
  have hb := capture h ha
  have hh := hb.pose _ (Nat.le_refl _)
  have hf := aligned ht k m
  refine ⟨by omega,(old_iff _ _).mp hc.1,?_,ha,hb,hh.1.symm.trans hf.1,hh.2.symm.trans hf.2⟩
  obtain ⟨j,rfl⟩ : ∃ j, t=trailDelay+j := ⟨t-trailDelay,by omega⟩
  exact returns k j

theorem common (h : AgreesBelow 0 u highwaySeed.toState)
    (hb : ∀ B : Nat, ∃ k, B≤k ∧ ¬EventuallyStandard (flip49 u k)) :
    ∃ b t q d, ∀ m, Arrival u (b+m) (t+104*m) q d := by
  obtain ⟨K,he⟩ := clear
  obtain ⟨b,hk,hb'⟩ := hb K
  obtain ⟨t,hc⟩ := intercept h hb'
  exact ⟨b,t,_,_,arrived h he hk hc⟩

end LangtonsAnt.Bilateral.Active.Mirror
