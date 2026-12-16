import BasinConeTest

/-!
# Replay on the actual trajectory

The purported two-site contradiction uses a footprint witness from
the real trajectory, potentially much earlier than the current
launch. No restriction at all is imposed on the ant's moves west of
the cut except the necessary gate at the neighboring column.
-/
namespace LangtonsAnt.Basin.Cone
open Oct Grid

structure Edge (s : State) (w : Nat) (q : Bool) (X Y : Int) : Prop where
  side : s.pos.1<X
  blank : Clear s X
  form : (axisParity s-X-Y-1)%2=tag w q
  here : ∀ v, Seen s X v → 0≤v-Y ∧ v-Y≤w
  west : ∀ v, Seen s (X-1) v → gate w q (v-Y)

variable {s : State} {N t m u w j k : Nat} {X Y : Int} {p : Point}
  {q : Bool} {b : Board} {d : Direction} {root : Tree}

theorem test.reject (ht : Thin s w) (hu : Paid s N X Y u)
    (h : Log s N X Y t p d b) (hk : test w j u p=true) : False := by
  let v : Point := (p.1,(j:Int)-3)
  have hv : (room v ∧ (w:Int)<(v.2-p.2).natAbs) ∧ u.testBit (cell v)=true := by
    simpa only [test,Bool.and_eq_true,decide_eq_true_eq,v] using hk
  obtain ⟨i,_,hi⟩ := hu v hv.1.1 hv.2
  have h0 : Seen s (X+p.1) (Y+p.2) := ⟨t,h.here⟩
  have h1 : Seen s (X+p.1) (Y+v.2) := ⟨i,hi⟩
  have := ht h0 h1
  have := ht h1 h0
  have := hv.1.2
  omega

theorem walk.sound (hE : Edge s w q X Y) (ht : Thin s w)
    (he : X+12≤(run s N).pos.1) (hk : walk root w q j k m u p d=true)
    (h : Log s N X Y t p d b) (hb : plane b m) (hu : Paid s N X Y u) :
    Return s N X (Keep s N X Y root) t := by
  induction k generalizing t m u p d b with
  | zero =>
    rw [walk] at hk
    split at hk
    · rename_i hw
      split at hk
      · rename_i hn
        have hs : Seen s (X-1) (Y+p.2) := ⟨t,by rw [h.here,vec,hn.1];rfl⟩
        have ha := hE.west _ hs
        rw [show Y+p.2-Y=p.2 by omega] at ha
        exact False.elim (hn.2 ha)
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,u,hk,?_,hu⟩
      exact fun a ha => (h.ink a).trans (hb a ha)
    split at hk
    · rename_i hn
      have hs : Seen s X (Y+p.2) := ⟨t,by rw [h.here,vec,hn.1,Int.add_zero]⟩
      have := hE.here _ hs
      omega
    exact False.elim (test.reject ht hu h hk)
  | succ k ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hk
    have hp := hk.1
    have hc : b p=m.testBit (cell p) := by rw [hb p hp.1,ink,ite_eq_left hp]
    obtain ⟨v,hv,hv',hw,hr⟩ :=
      ih hk.2 (Oct.onward h he hp hc) (hb.change hp) (hu.onward h (Oct.before h he hp) hp)
    exact ⟨v,by omega,hv',hw,hr⟩

theorem Edge.allowed (h : Edge s w q X Y) (hx : (run s t).pos.1=X)
    (hd : (run s t).dir=.east) : gate w q ((run s t).pos.2-Y) := by
  cases t with
  | zero => rw [run_zero] at hx;have := h.side;omega
  | succ t =>
    apply h.west
    have hu : (run s (t+1)).pos=move (run s t).pos .east := by
      rw [←hd];rfl
    rw [hu,move] at hx ⊢
    exact ⟨t,Prod.ext (by dsimp at *;omega) rfl⟩

theorem Closed.reject (tab : Closed w q) (ht : Thin s w)
    (he : X+12≤(run s N).pos.1) (hE : Edge s w q X Y) : False := by
  obtain ⟨root,hz,hv⟩ := tab
  apply blockade hE.side (by omega : X+9≤(run s N).pos.1) (Keep s N X Y root)
  · refine ⟨0,0,hz,?_,?_⟩
    · intro a ha
      have hx : X≤(vec X Y a).1 := by dsimp [vec]; omega
      simp [view,hE.blank _ hx,ink]
    · intro p _ hp; simp at hp
  · rintro a b ⟨m,u,hm,ha,hu⟩ hab
    refine ⟨m,u,hm,?_,hu⟩
    intro p hp
    have hx : X≤(vec X Y p).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha p hp
  · rintro t hi hx hd ⟨m,u,hm,hb,hu⟩
    have hh := arriving Y hi hx hd
    have hp := (parity Y hx hd).trans hE.form
    have hs := hE.here (run s t).pos.2 ⟨t,Prod.ext hx rfl⟩
    obtain ⟨k,j,hk⟩ := launch hv hm hp hs (hE.allowed hx hd)
    exact walk.sound hE ht he hk hh hb hu

end LangtonsAnt.Basin.Cone
