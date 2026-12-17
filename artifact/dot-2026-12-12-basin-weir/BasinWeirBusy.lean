import BasinWeirLoop

/-!
# A tied junction forces one adjacent peak to have a fourth visit

A white followed by two black visits uses one of the upper
sites on all three occasions. If those three peak visits were
exhaustive, the first would read white and every peak visit
would use this junction. In the low's return loop the other
endpoint would then use both lower legs and also read white.
That contradicts the three intervening white reads.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Cone Cape Pier Jetty Buoy

variable {s : State} {q : Bool} {x y : Int} {i k j : Nat} {P : Nat → Prop}

theorem holds (hc : Clear s x)
    (a : Touch s q x (y+1) i) (b : Touch s q x (y+1) k) (c : Touch s q x (y+1) j)
    (l : i<k) (u : k<j) (pi : P i) (pk : P k) (pj : P j)
    (h : ¬Credit 4 (Touch s q x (y+1))) :
    readColor s i=false ∧ ∀ n, Touch s q x (y+1) n → P n := by
  have all := fun n => cover (n:=n) a b c l u h
  obtain ⟨t,ht,w⟩ := Pier.Hit.fresh (b:=readColor s i) ⟨a,rfl⟩ hc
  have := all t w.here
  rw [show t=i by omega] at w
  refine ⟨w.color,?_⟩
  intro n v
  rcases all n v with rfl|rfl|rfl <;> assumption

theorem south_push (a : Tip s q x y)
    (hi : Pier.Hit s q x y i false) (hk : Pier.Hit s q x y k true)
    (hj : Pier.Hit s q x y j true) (l : i<k) (u : k<j)
    (b : South s q x y i) (v : Right s q x y i) :
    Credit 4 (Touch s q (x+1) (y+1)) := by
  apply Classical.byContradiction
  intro hn
  have h := a.limits.1
  have p := hi.here.pos h.side
  have back (n : Nat) (hn : Touch s q x (y+1) n) : L s q x y (leg q n) := by
    have := hn.pos h.side
    unfold L
    rw [show arm q (leg q n)=n by cases q <;> simp [arm,leg] <;> omega]
    exact hn
  have c : leg q i<leg q k := by cases q <;> simp [leg] <;> omega
  have d : leg q k<leg q j := by cases q <;> simp [leg] <;> omega
  obtain ⟨w,all⟩ := holds (P:=L s q x y) a.limits.2.clear v
    (h.black hk).2 (h.black hj).2 c d (back _ hi.here) (back _ hk.here) (back _ hj.here) hn
  obtain ⟨e,_,r,_,bad⟩ := legs (a.turn b)
  apply bad
  refine ⟨clear_turn a e (all _ e) r,?_⟩
  rwa [show leg q (arm q i)=i by cases q <;> simp [leg,arm] <;> omega]

theorem west_push (a : Tip s q x y)
    (hi : Pier.Hit s q (x+1) (y-1) i false) (hk : Pier.Hit s q (x+1) (y-1) k true)
    (hj : Pier.Hit s q (x+1) (y-1) j true) (l : i<k) (u : k<j)
    (b : West s q (x+1) (y-1) i) (v : North s q (x+1) (y-1) i) :
    Credit 4 (Touch s q (x+1) (y+1)) := by
  apply Classical.byContradiction
  intro hn
  have h := a.limits.2
  have p := hi.here.pos h.side
  have back (n : Nat) (hn : Touch s q (x+1) (y-1+1) n) : R s q x y (arm q n) := by
    have := hn.pos h.side
    unfold R
    rw [show y-1+1=y by omega] at hn
    rw [show leg q (arm q n)=n by cases q <;> simp [leg,arm] <;> omega]
    exact hn
  have f (n : Nat) (e : North s q (x+1) (y-1) n) : Touch s q (x+1) (y+1) (arm q n) := by
    unfold North at e
    rwa [show y-1+2=y+1 by omega] at e
  have c : arm q i<arm q k := by cases q <;> simp [arm] <;> omega
  have d : arm q k<arm q j := by cases q <;> simp [arm] <;> omega
  obtain ⟨w,all⟩ := holds (P:=R s q x y) h.clear (f _ v)
    (f _ (h.black hk).1) (f _ (h.black hj).1) c d
    (back _ hi.here) (back _ hk.here) (back _ hj.here) hn
  unfold West at b
  rw [show x+1-1=x by omega,show y-1+1=y by omega] at b
  obtain ⟨_,e,_,r,bad⟩ := legs (a.turn b)
  apply bad
  refine ⟨?_,clear_turn a e r (all _ e)⟩
  rwa [show arm q (leg q i)=i by cases q <;> simp [arm,leg] <;> omega]

end LangtonsAnt.Basin.Weir
