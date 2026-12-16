import ActiveAlign

/-!
# Black rays on a frozen wake

Use the checked last-visit table and the archived standard turn
word. A white read at a final visit paints a permanent black cell.
The two selected guide indices are the extreme transverse levels.
-/
namespace LangtonsAnt.Bilateral.Active.Wakes
open Trim Debit Focus Compact Onset Onset.Cost Mirror Corridor
open Align

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k m n t : Nat} {D : Int}

def Brush (i : Nat) := i<104 ∧ Last Onset.guide i ∧ certifiedColor i=false

theorem six : Brush 6 ∧ cyclePos 6=(-3,-1) := by
  refine ⟨⟨by decide,(last_iff (by decide : 6<104)).mpr (by decide),by decide⟩,?_⟩
  have hh : (run highwaySeed.toState 6).pos=((rowX 6:Int)-4,(rowY 6:Int)-8) :=
    (phase_digits ⟨6,by decide⟩).1
  rw [← seed_cycle_pos 6 (by decide),hh]
  decide

theorem forty_eight : Brush 48 ∧ cyclePos 48=(0,-8) := by
  refine ⟨⟨by decide,(last_iff (by decide : 48<104)).mpr (by decide),by decide⟩,?_⟩
  have hh : (run highwaySeed.toState 48).pos=((rowX 48:Int)-4,(rowY 48:Int)-8) :=
    (phase_digits ⟨48,by decide⟩).1
  rw [← seed_cycle_pos 48 (by decide),hh]
  decide

theorem Brush.terminal (h : Brush i) (m : Nat) :
    Last highwaySeed.toState (104*m+i) := by
  intro j hj he
  obtain ⟨l,hl,hj'⟩ : ∃ l, i<l ∧ j=l+m*104 := ⟨j-104*m,by omega,by omega⟩
  apply h.2.1 l hl
  change (run Onset.guide j).pos=(run Onset.guide (104*m+i)).pos at he
  rw [hj',show 104*m+i=i+m*104 by omega,
    (copies guide_highway l (Nat.zero_le _) m).1,
    (copies guide_highway i (Nat.zero_le _) m).1] at he
  apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at he ⊢ <;> omega

theorem Brush.white (h : Brush i) (m : Nat) :
    standardColor (104*m+i)=false := by
  rw [standardColor_eq_certifiedColor,certifiedColor,show (104*m+i)%104=i%104 by omega]
  exact h.2.2

theorem Brush.other (h : Brush i) (k m : Nat) :
    Last (ref k) (trailDelay+(104*m+i)) := by
  intro j hj he
  obtain ⟨l,hl,hj'⟩ : ∃ l, 104*m+i<l ∧ j=trailDelay+l :=
    ⟨j-trailDelay,by omega,by omega⟩
  apply h.terminal m l hl
  rw [hj',location,location,trail_tail_pos,trail_tail_pos] at he
  apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at he ⊢ <;> omega

theorem painted (hl : Last s i) (hw : readColor s i=false) (hi : i<n) :
    (run s n).board (run s i).pos=true := by
  have he : n=i+1+(n-(i+1)) := by omega
  rw [he,run_add s (i+1)]
  have hh : (run s (i+1)).board (run s i).pos=true := by
    change flip (run s i).board (run s i).pos (run s i).pos=true
    rw [flip_same]
    change (!(readColor s i))=true
    simp only [hw,Bool.not_false]
  refine (board_unchanged_of_avoids _ _ _ ?_).trans hh
  intro j _
  rw [← run_add]
  exact hl _ (by omega)

end LangtonsAnt.Bilateral.Active.Wakes

/-!
# Both edges of both deposited wakes are actually black

The protected old side has no influence at nonpositive weights up
to alignment. For each fixed ray site, use one sufficiently large
sample. The first two blocks adjacent to the aligned return tip are
not needed.
-/
namespace LangtonsAnt.Bilateral.Active.Wakes
open Trim Debit Focus Compact Onset Onset.Cost Mirror Corridor
open Align

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k m n t : Nat} {D : Int}

def slide (p : Point) (m : Nat) : Point := (p.1-2*m,p.2-2*m)

def mate (p : Point) : Point := (39-p.1,-37-p.2)

def BlackRay (s : State) (p : Point) := ∀ m, 3≤m → s.board (slide p m)=true

theorem stored (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k)
    (hp : Above k p) (hw : weight p≤0) :
    (limit u).board p=(run (ref k) (epoch k)).board p := by
  rw [← (agrees ha hk).board p hp,sampled ha hk]
  change ((run (ref k) (epoch k)).board p ^^ old u p)=_
  rw [cold u hw,Bool.xor_false]

theorem outbound (ha : AgreesBelow 0 u highwaySeed.toState) (h : Brush i) :
    BlackRay (limit u) (cyclePos i) := by
  intro m _
  let k := m+26
  let p := slide (cyclePos i) m
  have hk : 26≤k := by unfold k;omega
  have hx : -9≤weight (cyclePos i) ∧ weight (cyclePos i)≤0 := cycle_weight_check ⟨i,h.1⟩
  have hw : weight p≤0 := by simp only [weight,p,slide] at hx ⊢;omega
  have hp : Above k p := by simp only [Above,z,k,p,slide,weight] at hx ⊢;omega
  have ht : TrailStrip p := by
    have he := strip h.1
    simp only [TrailStrip,p,slide,trailCross] at he ⊢
    omega
  have hi : 104*m+i<phase49Time k := by have := h.1;unfold phase49Time k;omega
  have hb : readColor highwaySeed.toState (104*m+i)=false :=
    (guide_reads (104*m+i)).trans (h.white m)
  have he := painted (h.terminal m) hb hi
  rw [seed_pos_decomp m i h.1] at he
  change (limit u).board p=true
  rw [stored ha hk hp hw,avoid_wake hp ht hw,off hp]
  exact he

theorem inbound (ha : AgreesBelow 0 u highwaySeed.toState) (h : Brush i) :
    BlackRay (limit u) (mate (cyclePos i)) := by
  intro m hm
  let k := m+26
  let p := slide (mate (cyclePos i)) m
  have hk : 26≤k := by unfold k;omega
  have hx : -9≤weight (cyclePos i) ∧ weight (cyclePos i)≤0 := cycle_weight_check ⟨i,h.1⟩
  have hw : weight p≤0 := by simp only [weight,p,slide,mate] at hx ⊢;omega
  have hp : Above k p := by simp only [Above,z,k,p,slide,mate,weight] at hx ⊢;omega
  have hi : trailDelay+(104*26+i)<epoch k := by have := h.1;unfold epoch k;omega
  have hb : readColor (ref k) (trailDelay+(104*26+i))=false :=
    (Mirror.tail _ _).trans (h.white 26)
  have he := painted (h.other k 26) hb hi
  have hv : (run (ref k) (trailDelay+(104*26+i))).pos=p := by
    rw [location,trail_tail_pos,seed_pos_decomp 26 i h.1,southwest_offset]
    apply Prod.ext <;> simp only [p,slide,mate,k,addPoint] <;> omega
  rw [hv] at he
  exact (stored ha hk hp hw).trans he

theorem edges (ha : AgreesBelow 0 u highwaySeed.toState) :
    BlackRay (limit u) (-3,-1) ∧ BlackRay (limit u) (0,-8) ∧
    BlackRay (limit u) (39,-29) ∧ BlackRay (limit u) (42,-36) := by
  have h₀ := outbound ha six.1
  have h₁ := outbound ha forty_eight.1
  have h₂ := inbound ha forty_eight.1
  have h₃ := inbound ha six.1
  rw [six.2] at h₀ h₃
  rw [forty_eight.2] at h₁ h₂
  exact ⟨h₀,h₁,h₂,h₃⟩

end LangtonsAnt.Bilateral.Active.Wakes

/-!
# A southwest standard tail cannot occupy any of the shared levels

For the standard *pose* lane both longitudinal parities on every
transverse level are swept. Only one parity of black cells is used
on each of the four certified edge rays. The entry time t need not
be the least time and the input board may have infinite support.
-/
namespace LangtonsAnt.Bilateral.Active.Wakes
open Trim Debit Focus Compact Onset Onset.Cost Mirror Corridor
open Align

variable {s r u : State} {p q x v : Point} {d : Direction}
  {a b i j k m n t : Nat} {D : Int}

theorem heading (h : StandardHighwayFrom s t v) (hv : weight v<0) :
    (run s t).dir=.north ∧ v=(-2,-2) := by
  have hp := Onset.path h 104
  have hz : (run Onset.guide 104).pos=(-2,-2) := (guide_highway 0 (Nat.zero_le _)).1
  rw [(h.1 t (Nat.le_refl _)).1,hz] at hp
  have hr : v=rotatePoint (run s t).dir (-2,-2) := by
    apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at hp ⊢ <;> omega
  rw [hr] at hv ⊢
  have hh (d : Direction) (he : weight (rotatePoint d (-2,-2))<0) :
      d=.north ∧ rotatePoint d (-2,-2)=(-2,-2) := by
    cases d with
    | north => exact ⟨rfl,rfl⟩
    | south | east | west => simp only [rotatePoint,weight] at he;omega
  exact hh _ hv

theorem full_strip (h : StandardHighwayFrom s t v) (hv : weight v<0)
    (ht : TrailStrip (subPoint p (run s t).pos)) (hw : weight p+9≤weight (run s t).pos) :
    Scanned s p := by
  obtain ⟨i,hi,he⟩ := fills ht
  have hi' := valid hi
  obtain ⟨hd,hb⟩ := parts (strip hi') ht he
  have hx : -9≤weight (cyclePos i) ∧ weight (cyclePos i)≤0 := cycle_weight_check ⟨i,hi'⟩
  let m := (((cyclePos i).1+(run s t).pos.1-p.1)/2).toNat
  refine ⟨t+(104*m+i),?_⟩
  rw [Onset.path h,(heading h hv).1,Onset.guide,seed_pos_decomp m i hi']
  simp only [trailCross,weight,subPoint] at hd hb hw hx
  apply Prod.ext <;> simp only [m,rotatePoint,addPoint] <;> omega

theorem misses (h : StandardHighwayFrom s t v) (hv : weight v<0) (hb : BlackRay s p) :
    ¬TrailStrip (subPoint p (run s t).pos) := by
  intro ht
  let m := t+12+(weight p-weight (run s t).pos).toNat+(p.1-s.pos.1).toNat
  have hm : 3≤m := by unfold m;omega
  have hs : TrailStrip (subPoint (slide p m) (run s t).pos) := by
    simp only [TrailStrip,trailCross,slide,subPoint] at ht ⊢
    omega
  have hw : weight (slide p m)+9≤weight (run s t).pos := by
    simp only [m,weight,slide]
    omega
  have ha := arm_complete (by decide : 0<104) (zero_cycle h)
    (full_strip h hv hs hw) (hb m hm)
  have hn := arm_near (by decide : 0<104) ha
  simp only [Near,m,slide,↓reduceIte] at hn
  omega

def Outside (D : Int) := D≤ -11 ∨ (11≤D ∧ D≤59) ∨ 81≤D

theorem outside (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0) :
    Outside (trailCross (run (limit u) t).pos) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := edges ha
  have a₀ := misses h hv h₀
  have a₁ := misses h hv h₁
  have a₂ := misses h hv h₂
  have a₃ := misses h hv h₃
  simp only [Outside,TrailStrip,trailCross,subPoint] at a₀ a₁ a₂ a₃ ⊢
  omega

theorem disjoint (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0)
    (ht : TrailStrip (subPoint p (run (limit u) t).pos)) :
    ¬TrailStrip p ∧ ¬Lane p := by
  have he := outside ha h hv
  simp only [Outside,TrailStrip,Lane,trailCross,subPoint] at he ht ⊢
  omega

theorem avoids (ha : AgreesBelow 0 u highwaySeed.toState)
    (h : StandardHighwayFrom (limit u) t v) (hv : weight v<0) (n : Nat) :
    ¬TrailStrip (run (limit u) (t+n)).pos ∧ ¬Lane (run (limit u) (t+n)).pos := by
  apply disjoint ha h hv
  rw [Onset.path h,(heading h hv).1]
  have hs := trail_seed_run_strip n
  simp only [TrailStrip,trailCross,subPoint,addPoint,rotatePoint,Onset.guide] at hs ⊢
  omega

end LangtonsAnt.Bilateral.Active.Wakes
