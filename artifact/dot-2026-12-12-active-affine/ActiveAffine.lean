import ActiveBarrier

/-!
# A chart for the actual archived black intersection

The signed coordinate is relative to the southwest launch of the
aligned limit. The candidate set is depth independent.
-/
namespace LangtonsAnt.Bilateral.Active.Affine
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes Barrier

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t : Nat} {g e : Int} {c : Patch s k}

def target (r : State) (t i : Nat) (g : Int) : Point :=
  ((run r t).pos.1+(cyclePos i).1-2*g,(run r t).pos.2+(cyclePos i).2-2*g)

def Candidate (r : State) (t i : Nat) (g : Int) :=
  i ∈ freshPhases ∧ spur (target r t i g)

def code (i : Nat) (g : Int) : Int := 104*g+i

def Winner (r : State) (t i : Nat) (g : Int) :=
  Candidate r t i g ∧ ∀ l e, Candidate r t l e → code i g≤code l e

theorem Candidate.member (h : Candidate r t i g) :
    band r t (target r t i g) := by
  have hh := strip (valid h.1)
  simp only [band,target,TrailStrip,trailCross,subPoint] at hh ⊢
  omega

theorem Candidate.range (h : Candidate r t i g) :
    weight (run r t).pos-10≤4*g ∧ 4*g≤weight (run r t).pos+150 := by
  have hh := cycle_weight_check ⟨i,valid h.1⟩
  have hl := h.2.low
  have hw := h.2.level.2.2.1
  simp only [weight,target] at hh hl hw ⊢
  omega

theorem Candidate.interior (h : Candidate r t i g) (hb : ready r t b) :
    1≤(b : Int)+g := by
  have hx := h.range.1
  have hy := hb.2.2
  omega

theorem decode (hq : spur q) (hh : band r t q) :
    ∃ i g, Candidate r t i g ∧ q=target r t i g := by
  obtain ⟨i,hi,he⟩ := fills hh
  obtain ⟨hx,hy⟩ := parts (strip (valid hi)) hh he
  let g := ((run r t).pos.1+(cyclePos i).1-q.1)/2
  have hg : q=target r t i g := by
    simp only [subPoint,trailCross] at hx hy
    apply Prod.ext <;> simp only [target,g] <;> omega
  exact ⟨i,g,⟨hi,by rwa [← hg]⟩,hg⟩

theorem Winner.unique (h : Winner r t i g) (hh : Winner r t l e) : i=l ∧ g=e := by
  have hi := valid h.1.1
  have hl := valid hh.1.1
  have he := Int.le_antisymm (h.2 _ _ hh.1) (hh.2 _ _ h.1)
  unfold code at he
  omega

end LangtonsAnt.Bilateral.Active.Affine

/-!
# Exact first visits at the advertised readiness threshold

A fresh phase also has no earlier occurrence in block one: any
such occurrence would translate forward to a block where the
archived two-block freshness criterion already applies.
-/
namespace LangtonsAnt.Bilateral.Active.Affine
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes Barrier

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t : Nat} {g e : Int} {c : Patch s k}

def clock (t b i : Nat) (g : Int) := t+(104*((b : Int)+g).toNat+i)

theorem reading (h : Candidate r t i g) (hb : ready r t b) :
    (clock t b i g : Int)=(t:Int)+104*(b:Int)+code i g := by
  have hg := h.interior hb
  unfold clock code
  omega

theorem fresh (h : i ∈ freshPhases) (m : Nat) :
    FirstVisitAt highwaySeed.toState (104*m+i) := by
  have he := (seed_firstVisit_iff (by omega : 2≤m+2) (valid h)).mpr h
  have hn (j : Nat) : (run highwaySeed.toState (j+104+104)).pos=
      ((run highwaySeed.toState j).pos.1-4,(run highwaySeed.toState j).pos.2-4) := by
    rw [(highwaySeed_highway (j+104) (Nat.zero_le _)).1,
      (highwaySeed_highway j (Nat.zero_le _)).1]
    apply Prod.ext <;> simp only [Int.sub_eq_add_neg] <;> omega
  intro j hj hp
  apply he (j+104+104) (by omega)
  rw [show 104*(m+2)+i=104*m+i+104+104 by omega,hn,hn,hp]

theorem address (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) (hc : Candidate (limit u) t i g) :
    (run (limit u) (clock t b i g)).pos=slide (target (limit u) t i g) b := by
  have hh := hc.interior hb
  rw [clock,Onset.path h,(heading h hv).1,Onset.guide,
    seed_pos_decomp _ i (valid hc.1)]
  apply Prod.ext <;> simp only [addPoint,rotatePoint,slide,target] <;> omega

theorem first (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) (hc : Candidate (limit u) t i g) :
    FirstVisitAt (limit u) (clock t b i g) := by
  intro j hj he
  by_cases hj' : j<t
  · have ht := hb.2.1
    have hh := within u (by omega : j+8≤4*b)
    rw [he,address h hv hb hc] at hh
    have hl := hc.2.low
    simp only [Above,z,slide,weight] at hh hl
    omega
  obtain ⟨l,rfl⟩ : ∃ l, j=t+l := ⟨j-t,by omega⟩
  unfold clock at hj he
  apply fresh hc.1 ((b:Int)+g).toNat l (by omega)
  rw [Onset.path h,Onset.path h,(heading h hv).1,Onset.guide] at he
  simp only [addPoint,rotatePoint,Prod.mk.injEq] at he
  apply Prod.ext <;> omega

end LangtonsAnt.Bilateral.Active.Affine

/-!
# Reading off the earliest disagreement

All candidate sites are first queried at their displayed clock.
Minimization is over their depth-independent signed codes.
-/
namespace LangtonsAnt.Bilateral.Active.Affine
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes Barrier

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t : Nat} {g e : Int} {c : Patch s k}

theorem unique (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hi : Candidate (limit u) t i g) (hl : Candidate (limit u) t l e)
    (he : target (limit u) t i g=target (limit u) t l e) : i=l ∧ g=e := by
  obtain ⟨B,hB⟩ := Barrier.later (limit u) t
  have hb := hB B (Nat.le_refl _)
  have hp : (run (limit u) (clock t B i g)).pos=(run (limit u) (clock t B l e)).pos := by
    rw [address h hv hb hi,address h hv hb hl,he]
  have h₀ : ¬clock t B i g<clock t B l e := fun he => first h hv hb hl _ he hp
  have h₁ : ¬clock t B l e<clock t B i g := fun he => first h hv hb hi _ he hp.symm
  have hx := reading hi hb
  have hy := reading hl hb
  have hu := valid hi.1
  have hw := valid hl.1
  unfold code at hx hy
  omega

theorem before (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) (hf : Fault u b j) (hc : Candidate (limit u) t i g) :
    j≤clock t b i g := by
  apply Nat.le_of_not_gt
  intro hn
  have he := hf.first.2 _ hn
  rw [address h hv hb hc] at he
  obtain ⟨_,hw,hk⟩ := collision ha h hv hb hc.2 hc.member
  rw [delta,hw,hk] at he
  contradiction

theorem choose (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) (hf : Fault u b j) :
    ∃ i g, Winner (limit u) t i g ∧ j=clock t b i g := by
  obtain ⟨_,hq,hh,_⟩ := contact ha h hv hb hf
  obtain ⟨i,g,hg,he⟩ := decode hq hh
  have hx := before ha h hv hb hf hg
  have hp : (run (limit u) (clock t b i g)).pos=(run (limit u) j).pos := by
    rw [address h hv hb hg,← he]
    exact Barrier.project _ _
  have hj : j=clock t b i g := Nat.le_antisymm hx
    (Nat.le_of_not_gt (fun hy => first h hv hb hg _ hy hp.symm))
  refine ⟨i,g,⟨hg,?_⟩,hj⟩
  intro l e hl
  have hn := before ha h hv hb hf hl
  have hu := reading hg hb
  have hv' := reading hl hb
  omega

theorem obstruction (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) (hx : blocked (limit u) t) :
    ∃ j, Fault u b j :=
  fault ha hb.1 (fun hp => (transfer_iff ha h hv hb).mp hp hx)

theorem winner_iff (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0) :
    (∃ i g, Winner (limit u) t i g) ↔ blocked (limit u) t := by
  constructor
  · rintro ⟨_,_,hx⟩
    exact ⟨_,hx.1.2,hx.1.member⟩
  · intro hx
    obtain ⟨B,hB⟩ := Barrier.later (limit u) t
    have hb := hB B (Nat.le_refl _)
    obtain ⟨_,hf⟩ := obstruction ha h hv hb hx
    obtain ⟨i,g,hg,_⟩ := choose ha h hv hb hf
    exact ⟨i,g,hg⟩

end LangtonsAnt.Bilateral.Active.Affine

/-!
# An affine clock, for every sufficiently deep sample

No subsequence or choice of a different winner with depth is needed.
-/
namespace LangtonsAnt.Bilateral.Active.Affine
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes Barrier

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t : Nat} {g e : Int} {c : Patch s k}

theorem Winner.fault (hw : Winner (limit u) t i g)
    (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hb : ready (limit u) t b) : Fault u b (clock t b i g) := by
  have hx : blocked (limit u) t := ⟨_,hw.1.2,hw.1.member⟩
  obtain ⟨j,hf⟩ := obstruction ha h hv hb hx
  obtain ⟨l,e,he,rfl⟩ := choose ha h hv hb hf
  obtain ⟨rfl,rfl⟩ := he.unique hw
  exact hf

theorem future (hr : ready r t b) (hm : b≤m) :
    ready r t m := by
  unfold ready at hr ⊢
  omega

theorem shift (hc : Candidate r t i g) (hb : ready r t b) (m : Nat) :
    clock t (b+m) i g=clock t b i g+104*m := by
  have hu := reading hc hb
  have hv := reading hc (future hb (Nat.le_add_right b m))
  omega

theorem law (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (hx : blocked (limit u) t) :
    ∃ i g, Winner (limit u) t i g ∧
      (∀ l e, Winner (limit u) t l e → l=i ∧ e=g) ∧
      ∀ b, ready (limit u) t b →
        Fault u b (clock t b i g) ∧ Break (limit u) (sample u b) (clock t b i g) ∧
        (run (sample u b) (clock t b i g)).pos=slide (target (limit u) t i g) b ∧
        (∀ j, Fault u b j → j=clock t b i g) ∧
        (∀ m, clock t (b+m) i g=clock t b i g+104*m) := by
  obtain ⟨i,g,hw⟩ := (winner_iff ha h hv).mpr hx
  refine ⟨i,g,hw,fun _ _ he => he.unique hw,?_⟩
  intro b hb
  have hf := hw.fault ha h hv hb
  obtain ⟨_,_,_,hh⟩ := contact ha h hv hb hf
  refine ⟨hf,hh,(hf.poses _ (Nat.le_refl _)).1.trans (address h hv hb hw.1),?_,
    shift hw.1 hb⟩
  exact fun j hj => hj.first.unique hf.first

end LangtonsAnt.Bilateral.Active.Affine

/-!
# The two longer clocks on the actual orbit

Time since the phase-49 flip grows by 208 per unit of depth. Time
since the selected snapshot grows by 312. Neither is an assertion
that the selected absolute start times themselves form a progression.
-/
namespace LangtonsAnt.Bilateral.Active.Affine
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Mirror Corridor Align Descent Wakes Barrier

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k l m n t : Nat} {g e : Int} {c : Patch s k}

def flight (t b i : Nat) (g : Int) := epoch b+clock t b i g
def delay (a t b i : Nat) (g : Int) := a+phase49Time b+flight t b i g

theorem formula (hc : Candidate r t i g) (hb : ready r t b) (n a : Nat) :
    (flight t b i g : Int)=52213+(t:Int)+208*(b:Int)+code i g ∧
    (delay a t b i g : Int)=(a:Int)+53614+(t:Int)+312*(b:Int)+code i g ∧
    restart n a b+clock t b i g=n+delay a t b i g := by
  have hu := reading hc hb
  have hv := hb.1
  unfold restart delay flight epoch phase49Time trailDelay trailFlipTime
  omega

theorem slopes (hc : Candidate r t i g) (hb : ready r t b) (a m : Nat) :
    flight t (b+m) i g=flight t b i g+208*m ∧
    delay a t (b+m) i g=delay a t b i g+312*m := by
  have hx := formula hc hb 0 a
  have hy := formula hc (future hb (Nat.le_add_right b m)) 0 a
  omega

theorem actual (hs : Selected c a d x n b)
    (h : StandardHighwayFrom (limit (history c.core a d x)) t v)
    (hv : weight v<0)
    (hb : ready (limit (history c.core a d x)) t b)
    (hw : Winner (limit (history c.core a d x)) t i g) :
    (∀ j, j<clock t b i g →
      readColor s (restart n a b+j)=readColor (limit (history c.core a d x)) j) ∧
    readColor (limit (history c.core a d x)) (clock t b i g)=false ∧
    readColor s (n+delay a t b i g)=true ∧
    (run s (n+delay a t b i g)).pos=absolute (run s n)
      (world d x (slide (target (limit (history c.core a d x)) t i g) b)) := by
  have hf := hw.fault hs.protectedEntry h hv hb
  obtain ⟨_,_,_,hh⟩ := contact hs.protectedEntry h hv hb hf
  obtain ⟨hu,hk,hp⟩ := observed hs hf
  refine ⟨hu,hh.white,?_,?_⟩
  · rw [← (formula hw.1 hb n a).2.2,hk,hh.white] <;> rfl
  · rw [← (formula hw.1 hb n a).2.2,hp,address h hv hb hw.1]

theorem falling (hf : Falls c a d x)
    (h : StandardHighwayFrom (limit (history c.core a d x)) t v) :
    v=(-2,-2) ∧
    ∃ i g, Winner (limit (history c.core a d x)) t i g ∧
      ∀ B : Nat, ∃ T, ∀ n, T≤n → c.sel n → ∃ b,
        B≤b ∧ Selected c a d x n b ∧ ready (limit (history c.core a d x)) t b ∧
        Fault (history c.core a d x) b (clock t b i g) ∧
        readColor s (n+delay a t b i g)=true ∧
        (run s (n+delay a t b i g)).pos=absolute (run s n)
          (world d x (slide (target (limit (history c.core a d x)) t i g) b)) := by
  obtain ⟨he,hx,_⟩ := restriction hf h
  have hv := hf.negative (by decide : 0<104) h.1
  obtain ⟨i,g,hw⟩ := (winner_iff hf.1.1 h hv).mpr hx
  obtain ⟨K,hK⟩ := Barrier.later (limit (history c.core a d x)) t
  refine ⟨he,i,g,hw,?_⟩
  intro B
  obtain ⟨T,hT⟩ := Descent.select hf.1 (B+K)
  refine ⟨T,?_⟩
  intro n hn hg
  obtain ⟨b,hb,hs⟩ := hT n hn hg
  have hy := hK b (by omega)
  exact ⟨b,by omega,hs,hy,hw.fault hs.protectedEntry h hv hy,
    (actual hs h hv hy hw).2.2⟩

end LangtonsAnt.Bilateral.Active.Affine
