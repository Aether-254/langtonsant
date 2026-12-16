import BasinShelfMark

/-!
# Localize the original cone walks without changing either tree

The same syntactic test is replayed here. A collision witness must
lie in one of the twelve observed columns and before N. Its partner
is the current logged pose, which also lies strictly before N even
when its relative height is outside the storage rectangle.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Oct

variable {s : State} {N t m u j k : Nat} {X Y : Int} {p : Point}
  {q : Bool} {b : Board} {d : Direction} {root : Tree}

theorem collision (ht : Narrow s N X) (hu : Paid s N X Y u)
    (he : X+12≤(run s N).pos.1) (h : Log s N X Y t p d b)
    (hk : test 8 j u p=true) : False := by
  let v : Point := (p.1,(j:Int)-3)
  have hv : (room v ∧ ((8:Nat):Int)<(v.2-p.2).natAbs) ∧ u.testBit (cell v)=true := by
    simpa only [test,Bool.and_eq_true,decide_eq_true_eq,v] using hk
  have hx : 0≤p.1 ∧ p.1<12 := ⟨hv.1.1.1,hv.1.1.2.1⟩
  obtain ⟨i,hi,hu⟩ := hu v hv.1.1 hv.2
  have h₀ : Hit s N (X+p.1) (Y+p.2) := ⟨t,before he h hx.2,h.here⟩
  have h₁ : Hit s N (X+p.1) (Y+v.2) := ⟨i,hi,hu⟩
  have := ht (by omega) (by omega) h₀ h₁
  have := ht (by omega) (by omega) h₁ h₀
  have := hv.1.2
  omega

theorem follow (g : EdgeAt s N q X Y) (ht : Narrow s N X)
    (he : X+12≤(run s N).pos.1) (hk : walk root 8 q j k m u p d=true)
    (h : Log s N X Y t p d b) (hb : plane b m) (hu : Paid s N X Y u) :
    Return s N X (Keep s N X Y root) t := by
  induction k generalizing t m u p d b with
  | zero =>
    rw [walk] at hk
    split at hk
    · rename_i hw
      split at hk
      · rename_i hn
        have hs : Hit s N (X-1) (Y+p.2) :=
          ⟨t,before he h (by omega),by rw [h.here,vec,hn.1];rfl⟩
        have ha := g.west _ hs
        rw [show Y+p.2-Y=p.2 by omega] at ha
        exact False.elim (hn.2 ha)
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,u,hk,?_,hu⟩
      exact fun a ha => (h.ink a).trans (hb a ha)
    split at hk
    · rename_i hn
      have hs : Hit s N X (Y+p.2) :=
        ⟨t,before he h (by omega),by rw [h.here,vec,hn.1,Int.add_zero]⟩
      have := g.here _ hs
      omega
    exact False.elim (collision ht hu he h hk)
  | succ k ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hk
    have hp := hk.1
    have hc : b p=m.testBit (cell p) := by rw [hb p hp.1,ink,ite_eq_left hp]
    obtain ⟨v,hv,hv',hw,hr⟩ :=
      ih hk.2 (Oct.onward h he hp hc) (hb.change hp) (hu.onward h (Oct.before h he hp) hp)
    exact ⟨v,by omega,hv',hw,hr⟩

theorem EdgeAt.allowed (h : EdgeAt s N q X Y) (hi : t≤N) (hx : (run s t).pos.1=X)
    (hd : (run s t).dir=.east) : gate 8 q ((run s t).pos.2-Y) := by
  cases t with
  | zero => rw [run_zero] at hx;have := h.side;omega
  | succ t =>
    apply h.west
    have hu : (run s (t+1)).pos=move (run s t).pos .east := by
      rw [←hd];rfl
    rw [hu,move] at hx ⊢
    exact ⟨t,hi,Prod.ext (by dsimp at *;omega) rfl⟩

theorem reject (tab : Closed 8 q) (ht : Narrow s N X)
    (he : X+12≤(run s N).pos.1) (g : EdgeAt s N q X Y) : False := by
  obtain ⟨root,hz,hv⟩ := tab
  apply blockade g.side (by omega : X+9≤(run s N).pos.1) (Keep s N X Y root)
  · refine ⟨0,0,hz,?_,?_⟩
    · intro a ha
      have hx : X≤(vec X Y a).1 := by dsimp [vec]; omega
      simp [view,g.blank _ hx,ink]
    · intro p _ hp;simp at hp
  · rintro a b ⟨m,u,hm,ha,hu⟩ hab
    refine ⟨m,u,hm,?_,hu⟩
    intro p hp
    have hx : X≤(vec X Y p).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha p hp
  · rintro t hi hx hd ⟨m,u,hm,hb,hu⟩
    have hh := arriving Y hi hx hd
    have hp := (parity Y hx hd).trans g.form
    have hn : t<N := by
      by_cases ht : t=N
      · rw [ht] at hx;omega
      omega
    have hs := g.here (run s t).pos.2 ⟨t,hn,Prod.ext hx rfl⟩
    obtain ⟨k,j,hk⟩ := launch hv hm hp hs (g.allowed hi hx hd)
    exact follow g ht he hk hh hb hu

end LangtonsAnt.Basin.Cone.Shelf
