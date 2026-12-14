import NotchSquareFlanks
import NotchPrefix

/-!
# A remote southwest mark at the thirteen-mark cap

The wider crop lowers the guaranteed upper witnesses by one row.
Demand one extra row of separation when extracting the patch.
-/
namespace LangtonsAnt.LowBlack.Caps
open VirginCorner Notch TimeReversal

private theorem spare_spin (d : Direction) (u : State) :
    (back (rotateState d u)).pos = rotatePoint d (back u).pos := by
  have hh : oppositeC (rotateDir d u.dir) = rotateDir d (oppositeC u.dir) := by
    cases d <;> cases u.dir <;> rfl
  simp only [back,rotateState,rotatePoint_move,hh]

theorem Spare.rotate {v : State} {n R : Nat} (h : Spare v n R) (d : Direction) :
    Spare (rotateState d v) n R := by
  constructor
  · rw [rotate_run,spare_spin,small_rotate];exact h.start
  · rw [spare_spin,small_rotate];exact h.stop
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

private theorem spare_upper_pair {v : State} {R : Nat} (h : Spread R v) :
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

theorem Spare.patch {v : State} {n R : Nat} (h : Spare v n R) (hw : Spread R v)
    {p : Point} (hp : p.1 ≤ -(R : Int)-19 ∧ p.2 ≤ -(R : Int)-19)
    (hb : v.board p = true) :
    ∃ z, (∀ r, v.board r = true → NorthEast z r) ∧ Near z p ∧ Clear z v := by
  obtain ⟨a,ha,h₁,hx⟩ := side_maximum h.finite (fun q => -q.1) (fun q => -q.1) R p hb (by omega)
  obtain ⟨d,hd,h₂,hy⟩ := side_maximum h.finite (fun q => -q.2) (fun q => -q.2) R p hb (by omega)
  have hl (r : Point) (hr : v.board r = true) : NorthEast (a.1,d.2) r := by
    simp only [NorthEast]
    have := hx r hr
    have := hy r hr
    omega
  have h₀ := hl p hb
  simp only [NorthEast] at h₀
  obtain ⟨hw₁,hw₂⟩ := spare_upper_pair hw
  have hrot (z : Point) (hz : v.board z = true) :
      (rotateState .west v).board (rotatePoint .west z) = true := by
    simpa only [rotateState,rotatePoint_inverse] using hz
  have hh (r : Point) (hr : v.board r = true) (hu : r.1 < -(R : Int)-3)
      (ht : r.2 < -(R : Int)-3) : Near (a.1,d.2) r :=
    ⟨(h.rotate .west).floor_line (p := rotatePoint .west a) (r := rotatePoint .west r) hw₂ (show a.1 ≤ _ by omega) (hrot a ha) hu (hrot r hr),
     h.floor_line (p := d) (r := r) hw₁ (by omega) hd ht hr⟩
  refine ⟨(a.1,d.2),hl,hh p hb (by omega) (by omega),?_⟩
  intro r _ hra _ hrb hr
  exact hh r hr (by dsimp at hra;omega) (by dsimp at hrb;omega)

theorem Spare.blocked {v : State} {n R T L : Nat} (h : Spare v n R)
    (h₀ : Small R v.pos) (he : Small R (run v n).pos) (hw : Spread R v)
    (hr : 12080 ≤ R) (ht : -(R : Int) ≤ v.pos.1-T)
    (hp : Prefix v T L) (hin : T+L ≤ n)
    (hf : (run blank (12080+L)).pos.1 ≤ -(R : Int)-300 ∧
      (run blank (12080+L)).pos.2 ≤ -(R : Int)-300)
    (hb : v.board (run blank (12080+L)).pos = true) : False := by
  exact blocked_of_patch h.fresh h₀ he hr ht hp hin hf hb (h.patch hw ⟨by omega,by omega⟩ hb)

end LangtonsAnt.LowBlack.Caps
