import OuterWing

/-!
## Paying for the upper side without a northern witness

A remote mark in each upper quadrant may be far only sideways. If
there is no far northern mark, each flank has a far column. The
opposite flank bounds its width, so the two local four-mark tip
charges are disjoint. A quarter-turn supplies the column version.
-/
namespace LangtonsAnt.LowBlack.OuterCap
open VirginCorner Notch TimeReversal BoardTrace
open Caps (alongX Spread Flanks Upper side_maximum small_rotate tilt)

def Reservoir (R : Nat) (v : State) (b : Bool) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 8 ≤ xs.length ∧
    ∀ p ∈ xs, ¬ Small R p ∧ -(R : Int)-86 ≤ coord b p ∧ v.board p = true

structure Slab (v : State) (n R : Nat) : Prop where
  start : Small R (back (run v n)).pos
  stop : Small R (back v).pos
  fresh : ∀ p, (run v n).board p = true → Small R p
  finite : FiniteSupport v.board
  sparse : WideNotch.Sparse R v

private theorem spin (d : Direction) (u : State) :
    (back (rotateState d u)).pos = rotatePoint d (back u).pos := by
  have hh : oppositeC (rotateDir d u.dir) = rotateDir d (oppositeC u.dir) := by
    cases d <;> cases u.dir <;> rfl
  simp only [back,rotateState,rotatePoint_move,hh]

theorem Slab.rotate {v : State} {n R : Nat} (h : Slab v n R) (d : Direction) :
    Slab (rotateState d v) n R := by
  constructor
  · rw [rotate_run,spin,small_rotate];exact h.start
  · rw [spin,small_rotate];exact h.stop
  · intro p hp
    rw [rotate_run] at hp
    exact (small_rotate (inverseRotation d)).mp (h.fresh _ hp)
  · obtain ⟨xs,hx⟩ := h.finite
    exact ⟨xs.map (rotatePoint d),fun p hp => List.mem_map.mpr
      ⟨_,hx (rotatePoint (inverseRotation d) p) hp,inverse_rotatePoint _ _⟩⟩
  · intro xs hd hx
    let f := rotatePoint (inverseRotation d)
    have hm : (xs.map f).Nodup := by
      apply List.nodup_iff_pairwise_ne.mpr
      apply (List.nodup_iff_pairwise_ne.mp hd).map f
      intro a c hn heq
      exact hn (by simpa only [f,inverse_rotatePoint] using congrArg (rotatePoint d) heq)
    rw [← List.length_map (f := f)]
    apply h.sparse _ hm
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨fun hh => (hx _ hq).1 ((small_rotate _).mp hh),(hx _ hq).2⟩

private theorem upper_pair {v : State} {R : Nat} (h : Spread R v) :
    Upper v R ∧ Upper (rotateState .west v) R := by
  constructor
  · intro b
    obtain ⟨p,hb,hs,hx,hy⟩ := h (tilt b)
    refine ⟨p,hb,?_,?_,hs⟩ <;> cases b <;> simp [alongX,tilt,rotatePoint] at hx hy ⊢ <;> omega
  · intro b
    obtain ⟨p,hb,hs,hx,hy⟩ := h (if b then .north else .west)
    refine ⟨rotatePoint .west p,?_,?_,?_,fun hh => hs ((small_rotate _).mp hh)⟩
    · simpa only [rotateState,rotatePoint_inverse] using hb
    · cases b <;> simp [alongX,rotatePoint] at hx hy ⊢ <;> omega
    · cases b <;> simp [rotatePoint] at hx hy ⊢ <;> omega


private theorem outside {b : Bool} {p : Point} {R : Nat} (h : (R : Int) < alongX b p) :
    ¬ Small R p := by
  cases b <;> simp [alongX,Small] at h ⊢ <;> omega


namespace Slab
variable {v : State} {n R : Nat} (h : Slab v n R)
include h

theorem thin : WideNotch.Thin R v :=
  WideNotch.thin_of_reverse h.start h.stop h.fresh h.finite h.sparse

private theorem rim (hw : Flanks v (R+80)) (b : Bool) (p : Point) (hp : v.board p = true)
    (hx : (R : Int)+88 ≤ alongX b p) (r : Point) (hr : v.board r = true)
    (hg : (R : Int) < alongX b r) : alongX b p-6 ≤ alongX b r := by
  cases b
  · obtain ⟨q,hq,hy,_⟩ := hw true
    have rot (x : Point) (ha : v.board x = true) :
        (rotateState .south v).board (rotatePoint .south x) = true := by
      simpa only [rotateState,rotatePoint_inverse] using ha
    simp [alongX] at hx hy hg ⊢
    have hh := (h.rotate .south).thin.bounded false (p := rotatePoint .south p)
      (show -p.1 ≤ _ by omega) (rot _ hp) (q := rotatePoint .south q)
      (show _ ≤ -q.1 by omega) (rot _ hq) (r := rotatePoint .south r)
      (show -r.1 < _ by omega) (rot _ hr)
    change -r.1 ≤ -p.1+6 at hh;omega
  · obtain ⟨q,hq,hy,_⟩ := hw false
    simp [alongX] at hx hy hg ⊢
    have hh := h.thin.bounded false (p := p) (show p.1 ≤ _ by omega) hp
      (q := q) (show _ ≤ q.1 by omega) hq (r := r) (show r.1 < _ by omega) hr
    change r.1 ≤ p.1+6 at hh;omega

private theorem wing (hw : Flanks v (R+80)) (b : Bool) :
    ∃ X Y, Wing (back (run v n)) n R b X Y := by
  obtain ⟨p,hp,hx,hy⟩ := hw b
  obtain ⟨a,ha,_,h₁⟩ := side_maximum h.finite (alongX b) (alongX b) R p hp (by omega)
  obtain ⟨c,hc,hg,h₂⟩ := side_maximum h.finite Prod.snd (alongX b) R p hp (by omega)
  have hh := h₁ p hp (by omega)
  have hl := h₂ p hp (by omega)
  refine ⟨alongX b a,c.2,h.start,?_,h.fresh,by omega,by omega,?_,?_⟩
  · rw [back_run];exact h.stop
  · rw [back_run];exact ⟨c,hc,hg,rfl⟩
  · rw [back_run]
    intro r hr he
    exact ⟨h.rim hw b a ha (by omega) r hr he,h₁ r hr he,h₂ r hr he⟩

private theorem both (hv : Accepted) (hc : Complete) (hw : Flanks v (R+80)) :
    Reservoir R v true := by
  obtain ⟨_,_,hh⟩ := h.wing hw false
  obtain ⟨_,_,ht⟩ := h.wing hw true
  obtain ⟨xs,hx,lx,mx⟩ := hh.upper hv hc
  obtain ⟨ys,hy,ly,my⟩ := ht.upper hv hc
  rw [back_run] at mx my
  refine ⟨xs++ys,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hx,hy,fun z hz q hq he => ?_⟩
    subst q
    have h₁ := (mx z hz).1
    have h₂ := (my z hq).1
    simp [alongX] at h₁ h₂;omega
  · rw [List.length_append];omega
  · intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact ⟨outside (mx z hm).1,(mx z hm).2⟩
    · exact ⟨outside (my z hm).1,(my z hm).2⟩

private theorem upper (hv : Accepted) (hc : Complete) (hu : Upper v (R+80)) :
    Reservoir R v true := by
  by_cases hh : ∃ p, v.board p = true ∧ (R : Int)+7 ≤ p.2
  · obtain ⟨p,hp,hy⟩ := hh
    obtain ⟨xs,hd,hl,hx⟩ := h.thin.band eight_charge .east R (Nat.le_refl _) p
      (show _ ≤ p.2 by omega) hp
    refine ⟨xs,hd,hl,?_⟩
    intro q hq
    have ht : (R : Int) < q.2 := (hx q hq).1
    exact ⟨fun he => by have := he.2;omega,show _ ≤ q.2 by omega,(hx q hq).2⟩
  apply h.both hv hc
  intro b
  obtain ⟨p,hp,hx,hy,hs⟩ := hu b
  have hn : ¬ (R : Int)+7 ≤ p.2 := fun he => hh ⟨p,hp,he⟩
  refine ⟨p,hp,?_,hy⟩
  cases b <;> simp [alongX,Small] at hx hs ⊢ <;> omega

theorem reservoir (hv : Accepted) (hc : Complete) (hu : Spread (R+80) v) :
    ∀ b, Reservoir R v b := by
  obtain ⟨hu₁,hu₂⟩ := upper_pair hu
  intro b
  cases b
  · obtain ⟨xs,hd,hl,hx⟩ := (h.rotate .west).upper hv hc hu₂
    let f := rotatePoint (inverseRotation .west)
    refine ⟨xs.map f,?_,by rw [List.length_map];exact hl,?_⟩
    · apply List.nodup_iff_pairwise_ne.mpr
      apply (List.nodup_iff_pairwise_ne.mp hd).map f
      intro a c hn heq
      exact hn (by simpa only [f,inverse_rotatePoint] using congrArg (rotatePoint .west) heq)
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      obtain ⟨h₁,h₂,h₃⟩ := hx _ hq
      exact ⟨fun he => h₁ ((small_rotate _).mp he),h₂,h₃⟩
  · exact h.upper hv hc hu₁

end Slab
end LangtonsAnt.LowBlack.OuterCap
