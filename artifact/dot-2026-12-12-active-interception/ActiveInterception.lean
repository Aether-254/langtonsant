import ActiveCorridor

/-!
# Signed longitudinal coordinates of the positive return strip

The coordinate g is relative to the chosen canonical entry; it is
not a natural depth and it need not be positive.
-/
namespace LangtonsAnt.Bilateral.Active.Interception
open Trim Debit Focus Compact Mirror Corridor

variable {r u : State} {p q : Point} {i j k t : Nat} {g d : Int}

def site (i : Nat) (g : Int) : Point :=
  (39-(cyclePos i).1+2*g,-37-(cyclePos i).2+2*g)

def Positive (p : Point) := 0<weight p ∧ Lane p

theorem lane (hi : i ∈ freshPhases) (g : Int) : Lane (site i g) := by
  have hh := strip (valid hi)
  simp only [site,Lane,TrailStrip,trailCross] at hh ⊢
  omega

theorem lower (hi : i ∈ freshPhases) (hw : 0<weight (site i g)) : -2≤g := by
  have hc := cycle_weight_check ⟨i,valid hi⟩
  simp only [weight,site] at hw hc
  omega

theorem sharp : 48 ∈ freshPhases ∧ site 48 (-2)=(35,-33) ∧ Positive (site 48 (-2)) := by
  have hi : 48 ∈ freshPhases := by decide
  have he : site 48 (-2)=(35,-33) := by decide
  exact ⟨hi,he,by rw [he];decide,lane hi _⟩

theorem decode (hp : Positive p) :
    ∃ i g, i ∈ freshPhases ∧ -2≤g ∧ p=site i g := by
  let q : Point := (39-p.1,-37-p.2)
  have hs : TrailStrip q := by
    have hh := hp.2
    simp only [Lane,TrailStrip,q,trailCross] at hh ⊢
    omega
  obtain ⟨i,hi,he⟩ := fills hs
  obtain ⟨hx,hy⟩ := parts (strip (valid hi)) hs he
  let g := ((cyclePos i).1-q.1)/2
  have eg : p=site i g := by
    simp only [q,trailCross] at hx hy
    apply Prod.ext <;> simp only [site,g,q] <;> omega
  exact ⟨i,g,hi,lower hi (by rw [← eg];exact hp.1),eg⟩

def code (i : Nat) (g : Int) := 104*(g+2).toNat+i

def stamp (k i : Nat) (g : Int) := trailDelay+104*(k-2)+code i g

theorem display (hk : 26≤k) (hg : -2≤g) (i : Nat) :
    stamp k i g=trailDelay+(104*((k:Int)+g).toNat+i) := by
  unfold stamp code
  omega

theorem inject (hi : i ∈ freshPhases) (hj : j ∈ freshPhases)
    (hg : -2≤g) (hd : -2≤d) (he : code i g=code j d) : i=j ∧ g=d := by
  have hu := valid hi
  have hv := valid hj
  unfold code at he
  omega

end LangtonsAnt.Bilateral.Active.Interception

/-!
# Exact first visit and uniqueness

A fresh return copy is already well beyond block two. The earlier
nonperiodic prefix is below the protected cut; after it the return
position map is an injection of the standard seed's position trace.
-/
namespace LangtonsAnt.Bilateral.Active.Interception
open Trim Debit Focus Compact Mirror Corridor

variable {r u : State} {p q : Point} {i j k t : Nat} {g d : Int}

theorem address (hk : 26≤k) (hi : i ∈ freshPhases) (hg : -2≤g) :
    (run (ref k) (stamp k i g)).pos=site i g := by
  rw [display hk hg,location,trail_tail_pos,seed_pos_decomp _ i (valid hi),southwest_offset]
  simp only [site,addPoint,Prod.mk.injEq]
  omega

theorem first (hk : 26≤k) (hi : i ∈ freshPhases) (hw : 0<weight (site i g)) :
    FirstVisitAt (ref k) (stamp k i g) := by
  have hg := lower hi hw
  have hx := (seed_firstVisit_iff (by omega : 2≤((k:Int)+g).toNat) (valid hi)).mpr hi
  intro j hj he
  by_cases hh : j<trailDelay
  · have hy := safe hk (by omega : j<trailDelay+104*(k-2))
    rw [he,address hk hi hg] at hy
    omega
  rw [display hk hg] at hj he
  obtain ⟨a,ha,rfl⟩ : ∃ a, a<104*((k:Int)+g).toNat+i ∧ j=trailDelay+a :=
    ⟨j-trailDelay,by omega,by omega⟩
  apply hx a ha
  rw [location,location,trail_tail_pos,trail_tail_pos] at he
  simp only [addPoint,Prod.mk.injEq] at he
  apply Prod.ext <;> omega

theorem unique (hw : 0<weight p)
    (hi : i ∈ freshPhases) (hj : j ∈ freshPhases)
    (he : p=site i g) (hf : p=site j d) : i=j ∧ g=d := by
  have hu : 0<weight (site i g) := by rwa [← he]
  have hv : 0<weight (site j d) := by rwa [← hf]
  have hg := lower hi hu
  have hd := lower hj hv
  have ht : (run (ref 26) (stamp 26 i g)).pos=(run (ref 26) (stamp 26 j d)).pos := by
    rw [address (Nat.le_refl _) hi hg,address (Nat.le_refl _) hj hd,← he,← hf]
  have h₀ : ¬stamp 26 i g<stamp 26 j d := fun h => first (Nat.le_refl _) hj hv _ h ht
  have h₁ : ¬stamp 26 j d<stamp 26 i g := fun h => first (Nat.le_refl _) hi hu _ h ht.symm
  apply inject hi hj hg hd
  unfold stamp at h₀ h₁
  omega

theorem chart (hk : 26≤k) (hp : Positive p) :
    ∃ i g, i ∈ freshPhases ∧ -2≤g ∧ p=site i g ∧
      (∀ j d, j ∈ freshPhases → p=site j d → j=i ∧ d=g) ∧
      (run (ref k) (stamp k i g)).pos=p ∧ FirstVisitAt (ref k) (stamp k i g) := by
  obtain ⟨i,g,hi,hg,he⟩ := decode hp
  exact ⟨i,g,hi,hg,he,fun _ _ hj hf => unique hp.1 hj hi hf he,
    (address hk hi hg).trans he.symm,first hk hi (by rw [← he];exact hp.1)⟩

end LangtonsAnt.Bilateral.Active.Interception

/-!
# A minimum formula for the first old-side contact

Only old black sites in the positive return lane are candidates.
The minimum is asserted to exist precisely when that set is nonempty.
-/
namespace LangtonsAnt.Bilateral.Active.Interception
open Trim Debit Focus Compact Mirror Corridor

variable {r u : State} {p q : Point} {i j k t : Nat} {g d : Int}

def Mark (u : State) (i : Nat) (g : Int) :=
  i ∈ freshPhases ∧ 0<weight (site i g) ∧ u.board (site i g)=true

def Winner (u : State) (i : Nat) (g : Int) :=
  Mark u i g ∧ ∀ j d, Mark u j d → code i g≤code j d

def Dirty (u : State) := ∃ p, Positive p ∧ u.board p=true

theorem Mark.dirty (h : Mark u i g) : Dirty u :=
  ⟨_,⟨h.2.1,lane h.1 _⟩,h.2.2⟩

theorem dirty_iff : Dirty u ↔ ¬Clean u := by
  constructor
  · rintro ⟨p,hp,hb⟩ hh
    rw [hh _ hp.1 hp.2] at hb
    contradiction
  · intro hh
    apply Classical.byContradiction
    intro he
    apply hh
    intro p hw hl
    cases hb : u.board p with
    | false => rfl
    | true => exact False.elim (he ⟨p,⟨hw,hl⟩,hb⟩)

theorem before (hk : 26≤k) (hc : FirstContact (old u) (ref k) t)
    (h : Mark u i g) : t≤stamp k i g := by
  apply Nat.le_of_not_gt
  intro ht
  have he := hc.2 _ ht
  rw [address hk h.1 (lower h.1 h.2.1)] at he
  have hh := (old_iff u _).mpr h.2
  rw [he] at hh
  contradiction

theorem choose (hk : 26≤k) (hc : FirstContact (old u) (ref k) t) :
    ∃ i g, Winner u i g ∧ t=stamp k i g := by
  obtain ⟨hw,hb⟩ := (old_iff _ _).mp hc.1
  have hp : Positive (run (ref k) t).pos := ⟨hw,(full hk hw).mp ⟨t,rfl⟩⟩
  obtain ⟨i,g,hi,_,he,_,hv,hf⟩ := chart hk hp
  have hm : Mark u i g := ⟨hi,by rwa [← he],by rwa [← he]⟩
  have hg := before hk hc hm
  have ht : t=stamp k i g := Nat.le_antisymm hg
    (Nat.le_of_not_gt (fun h => hf _ h hv.symm))
  refine ⟨i,g,⟨hm,?_⟩,ht⟩
  intro j d hj
  have hh := before hk hc hj
  unfold stamp at ht hh
  omega

theorem Winner.unique (h : Winner u i g) (hh : Winner u j d) : i=j ∧ g=d :=
  inject h.1.1 hh.1.1 (lower h.1.1 h.1.2.1) (lower hh.1.1 hh.1.2.1)
    (Nat.le_antisymm (h.2 _ _ hh.1) (hh.2 _ _ h.1))

theorem nonempty : (∃ i g, Winner u i g) ↔ Dirty u := by
  constructor
  · rintro ⟨_,_,hh⟩
    exact hh.1.dirty
  · intro hh
    obtain ⟨_,hc⟩ := seen (Nat.le_refl 26) (dirty_iff.mp hh)
    obtain ⟨i,g,hg,_⟩ := choose (Nat.le_refl _) hc
    exact ⟨i,g,hg⟩

theorem Winner.contact (h : Winner u i g) (hk : 26≤k) :
    FirstContact (old u) (ref k) (stamp k i g) := by
  obtain ⟨t,hc⟩ := seen hk (dirty_iff.mp h.1.dirty)
  obtain ⟨j,d,hj,ht⟩ := choose hk hc
  obtain ⟨rfl,rfl⟩ := hj.unique h
  rwa [ht] at hc

theorem minimum (ha : AgreesBelow 0 u highwaySeed.toState) (hd : Dirty u) :
    ∃ i g, Winner u i g ∧ -2≤g ∧
      (∀ j d, Winner u j d → j=i ∧ d=g) ∧
      ∀ k, 26≤k →
        FirstContact (old u) (ref k) (stamp k i g) ∧
        Break (ref k) (flip49 u k) (stamp k i g) ∧
        (run (flip49 u k) (stamp k i g)).pos=site i g := by
  obtain ⟨i,g,hh⟩ := nonempty.mpr hd
  have hg := lower hh.1.1 hh.1.2.1
  refine ⟨i,g,hh,hg,fun _ _ h => h.unique hh,?_⟩
  intro k hk
  have hc := hh.contact hk
  have hb := capture ha hc
  exact ⟨hc,hb,(hb.pose _ (Nat.le_refl _)).1.symm.trans (address hk hh.1.1 hg)⟩

end LangtonsAnt.Bilateral.Active.Interception
