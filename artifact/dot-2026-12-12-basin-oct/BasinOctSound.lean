import BasinOctTree
import BasinOctShores
import BasinTierEdge

/-!
# Conditional local block rule

For a fixed cover L of the queried points (not including the
observation endpoint), any far-enough virgin column starts a block
of one through eight columns with at least eight entries per column
on average. Every launch is taken at an actual eastern cut crossing
and is replayed step by step on the original board.
-/
namespace LangtonsAnt.Basin.Oct

structure Checked : Prop where
  parts : Parts
  six : Closed 6
  seven : Closed 7

variable {s : State} {X Y a : Int} {N t j k m u r : Nat} {L : List Point}
  {p : Point} {b : Board} {d : Direction} {root : Tree}

theorem horizon_lower (r : Nat) : 9≤horizon r := by unfold horizon;split <;> decide
theorem horizon_upper (r : Nat) : horizon r≤12 := by unfold horizon;split <;> decide

theorem walk.sound (he : X+horizon r≤(run s N).pos.1)
    (hi : ∀ z, Hit s N X z → Y≤z ∧ z<Y+(r:Int))
    (no : ¬Earns L X) (hr : r≤bill L X) (hL : Covers s N L) (hj : j≤7)
    (hk : walk root r j k m u p d=true) (h : Log s N X Y t p d b)
    (hb : plane b m) (hu : Paid s N X Y u) : Return s N X (Keep s N X Y root) t := by
  have := horizon_lower r
  induction k generalizing t m u p d b with
  | zero =>
    rw [walk] at hk
    split at hk
    · rename_i hw
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,u,hk,?_,hu⟩
      exact fun q hq => (h.ink q).trans (hb q hq)
    split at hk
    · rename_i ho
      have hh := hi _ (h.hit (by omega) ho.1)
      omega
    exact False.elim (no (hu.earns hL hj hr (of_decide_eq_true hk)))
  | succ k ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hk
    have hw := hk.1
    have hp : room p :=
      ⟨hw.1,Int.lt_of_lt_of_le hw.2.1 (horizon_upper r),hw.2.2⟩
    have he' : X+p.1<(run s N).pos.1 := by have := hw.2.1;omega
    have hc : b p=m.testBit (cell p) := by rw [hb p hp.1,ink,ite_eq_left hp]
    obtain ⟨v,hv,ht,hw,hr⟩ :=
      ih hk.2 (Tier.tick h he' hc) (hb.change hp) (hu.onward h (Tier.before h he') hp)
    exact ⟨v,by omega,ht,hw,hr⟩

theorem Closed.block (tab : Closed r)
    (hs : s.pos.1<X) (hc : Clear s X) (he : X+horizon r≤(run s N).pos.1)
    (hi : ∀ z, Hit s N X z → Y≤z ∧ z<Y+(r:Int))
    (hr : r≤bill L X) (hL : Covers s N L) : Earns L X := by
  apply Classical.byContradiction
  intro no
  have := horizon_lower r
  obtain ⟨root,hz,hv⟩ := tab ((axisParity s-X-Y-1)%2) (by omega) (by omega)
  apply blockade hs (by omega : X+9≤(run s N).pos.1) (Keep s N X Y root)
  · refine ⟨0,0,hz,?_,?_⟩
    · intro q hq
      have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
      simp [view,hc _ hx,ink]
    · intro p _ hp; simp at hp
  · rintro a b ⟨m,u,hm,ha,hu⟩ hab
    refine ⟨m,u,hm,?_,hu⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha q hq
  · rintro t ht hx hd ⟨m,u,hm,hb,hu⟩
    have hh := arriving Y ht hx hd
    have hj := hi _ (hh.hit (by omega) rfl)
    dsimp only at hj
    obtain ⟨k,j,hj,hk⟩ := launch hv hm (parity _ hx hd) (by omega)
    exact walk.sound he hi no hr hL hj hk hh hb hu

theorem Closed.early (tab : Closed 6) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+9≤(run s N).pos.1) (hL : Covers s N L) :
    7≤bill L X ∨ Earns L X := by
  by_cases h7 : Many s N X 7
  · exact Or.inl (h7.charge hL)
  obtain ⟨Y,hh⟩ := Basin.block hs hc he h7
  right
  apply tab.block (Y:=Y) hs hc he _ (column hs hc he hL) hL
  intro z hz
  have := hh z hz
  omega

theorem Checked.local_block (tab : Checked)
    (hs : s.pos.1<X) (hc : Clear s X) (he : X+12≤(run s N).pos.1)
    (hL : Covers s N L) : Earns L X := by
  by_cases h8 : Many s N X 8
  · refine ⟨1,by decide,by decide,?_⟩
    have := h8.charge hL
    rw [show 1=0+1 by rfl,next_amount]
    simp only [Int.natCast_zero,Int.add_zero]
    omega
  have hd : X+9≤(run s N).pos.1 := by omega
  by_cases h7 : Many s N X 7
  · obtain ⟨Y,hh⟩ := tab.parts.band hs hc he h7 h8
    apply tab.seven.block (Y:=Y) hs hc he _ (h7.charge hL) hL
    intro z hz
    have := hh z hz
    omega
  obtain ⟨Y,hh⟩ := Basin.block hs hc hd h7
  apply tab.six.block (Y:=Y) hs hc hd _ (column hs hc hd hL) hL
  intro z hz
  have := hh z hz
  omega

end LangtonsAnt.Basin.Oct
