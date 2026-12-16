import BasinLaceBand

/-! Coverage at the shortened first-arrival horizons. -/
namespace LangtonsAnt.Basin.Lace
open Oct

variable {s : State} {X Y a : Int} {N t j k m u r w q : Nat} {L : List Point}
  {p : Point} {b : Board} {d : Direction} {root : Tree}

theorem walk.sound (hw0 : 0<w) (he : X+(w:Int)≤(run s N).pos.1)
    (hi : ∀ z, Hit s N X z → Y≤z ∧ z<Y+(r:Int))
    (no : ¬Repay (bill L) X w q) (hr : r≤bill L X) (hL : Covers s N L) (hj : j≤7)
    (hk : walk root r w q j k m u p d=true) (h : Log s N X Y t p d b)
    (hb : plane b m) (hu : Paid s N X Y u) : Return s N X (Keep s N X Y root) t := by
  induction k generalizing t m u p d b with
  | zero =>
    rw [walk] at hk
    split at hk
    · rename_i hw
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,u,hk,?_,hu⟩
      exact fun q hq => (h.ink q).trans (hb q hq)
    split at hk
    · rename_i ho
      have hh := hi _ (Tier.mark h (by omega) ho.1)
      omega
    obtain ⟨hw,hp⟩ := of_decide_eq_true hk
    have ht := hu.amount hL hj
    exact False.elim (no ⟨j+1,by omega,by omega,by rw [cash_value];omega⟩)
  | succ k ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hk
    have hp := hk.1.1
    have he' : X+p.1<(run s N).pos.1 := by have := hk.1.2;omega
    have hc : b p=m.testBit (cell p) := by rw [hb p hp.1,ink,ite_eq_left hp]
    obtain ⟨v,hv,ht,hw,hr⟩ :=
      ih hk.2 (Tier.tick h he' hc) (hb.change hp) (hu.onward h (Tier.before h he') hp)
    exact ⟨v,by omega,ht,hw,hr⟩

theorem Closed.block (tab : Closed r w q) (hw0 : 0<w)
    (hs : s.pos.1<X) (hc : Clear s X) (he : X+(w:Int)≤(run s N).pos.1)
    (hi : ∀ z, Hit s N X z → Y≤z ∧ z<Y+(r:Int))
    (hr : r≤bill L X) (hL : Covers s N L) : Repay (bill L) X w q := by
  apply Classical.byContradiction
  intro no
  obtain ⟨root,hz,hv⟩ := tab ((axisParity s-X-Y-1)%2) (by omega) (by omega)
  apply Tier.sweep (N:=N) hs (by omega) (Keep s N X Y root)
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
    have hj := hi _ (Tier.mark hh (by omega) rfl)
    dsimp only at hj
    obtain ⟨k,j,hj,hk⟩ := launch hv hm (parity _ hx hd) (by omega)
    exact walk.sound hw0 he hi no hr hL hj hk hh hb hu


end LangtonsAnt.Basin.Lace
