import ActiveWakes
import ActiveDescent

/-!
# All black off-wake sites at the archival return entry

A black mark outside both diagonal bands must have been queried
during the checked finite transient. Extract bounds from the box
of that trajectory, without another numerical replay.
-/
namespace LangtonsAnt.Bilateral.Active.Barrier
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k m n t : Nat} {c : Patch s k}

def clean (p : Point) := ¬TrailStrip p ∧ ¬Lane p

def spur (q : Point) := clean q ∧ (run trailStart trailDelay).board q=true

def lift (p : Point) (k : Nat) : Point := (p.1+2*k,p.2+2*k)

theorem screen (h : ¬TrailStrip q) : trailStart.board q=false := by
  rw [trailStart,flippedAt_toState]
  have hv : q≠(run highwaySeed.toState trailFlipTime).pos := by
    intro he
    apply h
    rw [he]
    exact trail_seed_run_strip _
  rw [flipCell_board_ne hv]
  exact trail_seed_run_white h _

theorem spur.queried (h : spur q) : ∃ i, i<trailDelay ∧ (run trailStart i).pos=q := by
  apply Classical.byContradiction
  intro he
  have hh := board_unchanged_of_avoids trailStart q trailDelay
    (fun i hi hg => he ⟨i,hi,hg⟩)
  rw [screen h.1.1,h.2] at hh
  contradiction

theorem spur.boxed (h : spur q) :
    -71≤q.1 ∧ q.1≤56 ∧ -79≤q.2 ∧ q.2≤48 := by
  obtain ⟨i,hi,rfl⟩ := h.queried
  have hb := Corridor.boxed trail_prefix_check
  rw [trailPackedInput_toState] at hb
  have hh : InBox (run (trailFrame trailStart) i).pos := hb i hi
  rw [trailFrame_run] at hh
  have he := trailUnframe_pos (run trailStart i)
  rw [← he]
  simp only [InBox,trailUnframePoint,subPoint,rotatePoint] at hh ⊢
  omega

theorem spur.level (h : spur q) :
    -119≤trailCross q ∧ trailCross q≤135 ∧ -150≤weight q ∧ weight q≤104 := by
  have hh := h.boxed
  unfold trailCross weight
  omega

theorem lift_clean (h : clean p) (k : Nat) : clean (lift p k) := by
  simp only [clean,lift,TrailStrip,Lane,trailCross] at h ⊢
  omega

theorem slide_clean (h : clean p) (k : Nat) : clean (slide p k) := by
  simp only [clean,slide,TrailStrip,Lane,trailCross] at h ⊢
  omega

theorem retract (p : Point) (k : Nat) : lift (slide p k) k=p := by
  apply Prod.ext <;> simp only [lift,slide] <;> omega

theorem project (p : Point) (k : Nat) : slide (lift p k) k=p := by
  apply Prod.ext <;> simp only [lift,slide] <;> omega

end LangtonsAnt.Bilateral.Active.Barrier

/-!
# Exact off-wake disagreement at every sufficiently deep sample

The archival return transient shifts southwest with depth. None of
its off-wake marks persist at any fixed nonpositive off-wake site
in the limit. Conversely every off-wake mark falls strictly below
the aligned high-side agreement threshold.
-/
namespace LangtonsAnt.Bilateral.Active.Barrier
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k m n t : Nat} {c : Patch s k}

theorem archived_at (hc : clean p) (k d : Nat)
    (h : ∀ j, Lane (run (ref k) (d+j)).pos) :
    (run (ref k) (d+104*(k-2))).board p=(run trailStart d).board (lift p k) := by
  have hh : (run (run (ref k) d) (104*(k-2))).board p=
      (run (ref k) d).board p := by
    apply board_unchanged_of_avoids
    intro j _ he
    rw [← run_add] at he
    apply hc.2
    rw [← he]
    exact h j
  have ht : (run (ref k) d).board p=(run (ref49 k) d).board p :=
    (flip49_seed_ref_run k d).board p (Or.inr (Or.inl hc.1))
  have he : subPoint p (offset (-2,-2) k)=lift p k := by
    rw [southwest_offset]
    apply Prod.ext <;> simp only [subPoint,lift] <;> omega
  have hg (j : Nat) : (run (ref49 k) j).board p=(run trailStart j).board (lift p k) := by
    rw [ref49,translate_run,← he] <;> rfl
  rw [run_add _ d]
  exact hh.trans (ht.trans (hg d))

theorem archived (hc : clean p) (k : Nat) :
    (run (ref k) (epoch k)).board p=(run trailStart trailDelay).board (lift p k) :=
  archived_at hc k trailDelay (Mirror.returns k)

theorem literal (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k)
    (hc : clean p) (hw : weight p≤0) :
    (sample u k).board p=(run trailStart trailDelay).board (lift p k) := by
  rw [sampled ha hk]
  change ((run (ref k) (epoch k)).board p ^^ old u p)=_
  rw [cold u hw,Bool.xor_false,archived hc]

theorem white (ha : AgreesBelow 0 u highwaySeed.toState)
    (hc : clean p) (hw : weight p≤0) : (limit u).board p=false := by
  let k := 27+(-weight p).toNat
  have hk : 26≤k := by unfold k;omega
  have hp : Above k p := by unfold Above z k;omega
  rw [stored ha hk hp hw,archived hc]
  apply Bool.eq_false_iff.mpr
  intro hb
  have hh := spur.level (q:=lift p k) ⟨lift_clean hc k,hb⟩
  simp only [lift,k,weight] at hh
  omega

theorem spur.low (h : spur q) : weight q<2 := by
  apply Int.lt_of_not_ge
  intro he
  have hw : weight (slide q 26)≤0 := by
    have hh := h.level
    simp only [weight,slide] at hh ⊢
    omega
  have hp : Above 26 (slide q 26) := by
    simp only [Above,z,weight,slide] at he ⊢
    omega
  have ha : AgreesBelow 0 highwaySeed.toState highwaySeed.toState :=
    ⟨rfl,rfl,fun _ _ => rfl⟩
  have hg := slide_clean h.1 26
  have hh := (agrees ha (by decide : 26≤26)).board _ hp
  rw [white ha hg hw,literal ha (by decide : 26≤26) hg hw,retract,h.2] at hh
  contradiction

theorem difference (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k)
    (hc : clean p) (hw : weight p≤0) :
    delta (limit u) (sample u k) p=true ↔ spur (lift p k) := by
  rw [delta,white ha hc hw,Bool.false_xor,literal ha hk hc hw]
  exact ⟨fun h => ⟨lift_clean hc k,h⟩,fun h => h.2⟩

end LangtonsAnt.Bilateral.Active.Barrier

/-!
# Exact transfer criterion for a southwest standard limit

No nontranslation or one-escape hypothesis is used in this section.
All candidate sites are actual black marks at the archived time.
-/
namespace LangtonsAnt.Bilateral.Active.Barrier
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k m n t : Nat} {c : Patch s k}

def band (r : State) (t : Nat) (q : Point) :=
  TrailStrip (subPoint q (run r t).pos)

def blocked (r : State) (t : Nat) := ∃ q, spur q ∧ band r t q

def ready (r : State) (t b : Nat) := 26≤b ∧ t+8≤4*b ∧
  11≤weight (run r t).pos+4*(b : Int)

theorem later (r : State) (t : Nat) : ∃ B, ∀ b, B≤b → ready r t b := by
  refine ⟨26+t+(-weight (run r t).pos).toNat,?_⟩
  intro b hb
  unfold ready
  omega

theorem contact (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) (hf : Fault u b j) :
    t<j ∧ spur (lift (run (limit u) j).pos b) ∧
      band (limit u) t (lift (run (limit u) j).pos b) ∧ Break (limit u) (sample u b) j := by
  have ht : t<j := by have hy := hb.2.1;have hz := hf.late;omega
  have hw : weight (run (limit u) j).pos≤0 := by
    have hx := hf.low
    have hy := hb.1
    unfold z at hx
    omega
  have he : band (limit u) t (run (limit u) j).pos := by
    unfold band
    rw [show j=t+(j-t) by omega,Onset.path h,(heading h hv).1]
    have hs := trail_seed_run_strip (j-t)
    simp only [TrailStrip,trailCross,subPoint,addPoint,rotatePoint,Onset.guide] at hs ⊢
    omega
  have hc : clean (run (limit u) j).pos := disjoint ha h hv he
  refine ⟨ht,(difference ha hb.1 hc hw).mp hf.first.1,?_,?_⟩
  · simp only [band,lift,TrailStrip,trailCross,subPoint] at he ⊢
    omega
  · have hg := agrees ha hb.1
    have hy := Mirror.cross hf.first (white ha hc hw)
    rw [← masked hg.pos hg.dir] at hy
    exact hy

theorem collision (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) (hq : spur q) (hh : band (limit u) t q) :
    Scanned (limit u) (slide q b) ∧ (limit u).board (slide q b)=false ∧
    (sample u b).board (slide q b)=true := by
  have he := hq.low
  have hk := hb.1
  have hw : weight (slide q b)≤0 := by simp only [weight,slide] at he ⊢;omega
  have hc := slide_clean hq.1 b
  refine ⟨full_strip h hv ?_ ?_,white ha hc hw,?_⟩
  · simp only [band,TrailStrip,trailCross,slide,subPoint] at hh ⊢
    omega
  · have hg := hb.2.2
    simp only [weight,slide] at he hg ⊢
    omega
  · rw [literal ha hk hc hw,retract,hq.2]

theorem transfer_iff (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) :
    Path (sample u b) (limit u) ↔ ¬blocked (limit u) t := by
  constructor
  · intro hp
    rintro ⟨q,hq,hh⟩
    obtain ⟨hc,hw,hk⟩ := collision ha h hv hb hq hh
    have hh' : Path (limit u) (sample u b) := fun i => ⟨(hp i).1.symm,(hp i).2.symm⟩
    have he := hh'.agree hc
    rw [hw,hk] at he
    contradiction
  · intro hn
    apply Classical.byContradiction
    intro he
    obtain ⟨j,hj⟩ := fault ha hb.1 he
    obtain ⟨_,hq,hh,_⟩ := contact ha h hv hb hj
    exact hn ⟨_,hq,hh⟩

end LangtonsAnt.Bilateral.Active.Barrier

/-!
# Application to the protected one-escape branch

The unbounded descent conclusion supplies the negative-drift
hypothesis; the forced comparison disagreements imply that at least
one of the black transient marks actually lies in the new band.
-/
namespace LangtonsAnt.Bilateral.Active.Barrier
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k m n t : Nat} {c : Patch s k}

def color : Direction → Int
  | .north | .south => 0
  | .east | .west => 1

theorem parity (u : State) (n : Nat) :
    trailCross (run (limit u) n).pos%2=color (run (limit u) n).dir := by
  have advance (r : State) (hr : trailCross r.pos%2=color r.dir) :
      trailCross (step r).pos%2=color (step r).dir := by
    change trailCross (move r.pos (turn (r.board r.pos) r.dir))%2=
      color (turn (r.board r.pos) r.dir)
    cases r.board r.pos <;> cases hd : r.dir <;> rw [hd] at hr <;>
      simp [turn,Direction.left,Direction.right,move,trailCross,color] at hr ⊢ <;> omega
  induction n with
  | zero => rfl
  | succ n ih => exact advance _ ih

def Feasible (D : Int) := D%2=0 ∧
  ((-126≤D ∧ D≤ -12) ∨ (12≤D ∧ D≤58) ∨ (82≤D ∧ D≤136))

theorem lane (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : blocked (limit u) t) : Feasible (trailCross (run (limit u) t).pos) := by
  have hp := parity u t
  rw [(heading h hv).1,color] at hp
  have hn := outside ha h hv
  obtain ⟨q,hq,hh⟩ := hb
  have hx := hq.level
  simp only [Feasible,Outside,band,TrailStrip,trailCross,subPoint] at hp hn hh hx ⊢
  omega

theorem hits (hf : Falls c a d x)
    (h : StandardHighwayFrom (limit (history c.core a d x)) t v) (B : Nat) :
    ∃ n b j, B≤n ∧ B≤b ∧ c.sel n ∧ Selected c a d x n b ∧ t<j ∧
      Fault (history c.core a d x) b j ∧
      spur (lift (run (limit (history c.core a d x)) j).pos b) ∧
      band (limit (history c.core a d x)) t (lift (run (limit (history c.core a d x)) j).pos b) ∧
      Break (limit (history c.core a d x)) (sample (history c.core a d x) b) j := by
  have hv := hf.negative (by decide : 0<104) h.1
  obtain ⟨K,hK⟩ := later (limit (history c.core a d x)) t
  obtain ⟨T,hT⟩ := hf.2 (K+B)
  obtain ⟨n,hn,hg⟩ := c.often (T+B)
  obtain ⟨b,j,hb,hy,hh⟩ := hT n (by omega) hg
  obtain ⟨ht,hx,hm,hs⟩ := contact hy.protectedEntry h hv (hK b (by omega)) hh
  exact ⟨n,b,j,by omega,by omega,hg,hy,ht,hh,hx,hm,hs⟩

theorem restriction (hf : Falls c a d x)
    (h : StandardHighwayFrom (limit (history c.core a d x)) t v) :
    v=(-2,-2) ∧ blocked (limit (history c.core a d x)) t ∧
      Feasible (trailCross (run (limit (history c.core a d x)) t).pos) := by
  have hv := hf.negative (by decide : 0<104) h.1
  obtain ⟨_,_,_,_,_,_,hg,_,_,hx,hm,_⟩ := hits hf h 0
  have hb : blocked (limit (history c.core a d x)) t := ⟨_,hx,hm⟩
  exact ⟨(heading h hv).2,hb,lane hg.protectedEntry h hv hb⟩

end LangtonsAnt.Bilateral.Active.Barrier
