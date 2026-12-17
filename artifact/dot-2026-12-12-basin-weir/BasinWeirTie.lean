import BasinWeirSpill

/-!
# Three incidences force a junction white before two blacks

Only one white route at the junction uses a specified higher
neighbor. Hence three distinct incidences at the same neighbor
include two distinct black visits. The earlier of these blacks
has a preceding white by the actual initial color.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Cone Cape Pier Jetty Buoy

def Tie (s : State) (q : Bool) (x y : Int) : Prop :=
  ∃ a b c, a<b ∧ b<c ∧ Pier.Hit s q x y a false ∧
    Pier.Hit s q x y b true ∧ Pier.Hit s q x y c true

variable {s : State} {q : Bool} {x y : Int} {i k j : Nat} {P : Nat → Prop}

theorem tie (h : Station s q x y)
    (ei : Touch s q x (y+1) i) (ek : Touch s q x (y+1) k) (ej : Touch s q x (y+1) j)
    (l : i<k) (u : k<j) (a : P i) (b : P k) (c : P j)
    (single : ∀ v w, Pier.Hit s q x y v false → Pier.Hit s q x y w false →
      P v → P w → v=w) : Tie s q x y := by
  have load (v w) (hv : Pier.Hit s q x y v true) (hw : Pier.Hit s q x y w true)
      (lt : v<w) : Tie s q x y := by
    obtain ⟨n,hn,p⟩ := hv.fresh h.clear
    have := p.diff hv
    exact ⟨n,v,w,by omega,lt,p,hv,hw⟩
  have dark (v w) (hv : Pier.Hit s q x y v false) (hw : Touch s q x (y+1) w)
      (p : P v) (r : P w) (ne : v≠w) : Pier.Hit s q x y w true := by
    refine ⟨hw,?_⟩
    cases e : readColor s w
    · exact False.elim (ne (single _ _ hv ⟨hw,e⟩ p r))
    rfl
  cases e : readColor s i
  · exact load _ _ (dark _ _ ⟨ei,e⟩ ek a b (by omega))
      (dark _ _ ⟨ei,e⟩ ej a c (by omega)) u
  cases f : readColor s k
  · exact load _ _ ⟨ei,e⟩ (dark _ _ ⟨ek,f⟩ ej b c (by omega)) (by omega)
  exact load _ _ ⟨ei,e⟩ ⟨ek,f⟩ l

theorem tie_left (a : Tip s q x y) (p : Stripe s q (x+1) y i k j)
    (hi : L s q x y i) (hk : L s q x y k) (hj : L s q x y j) : Tie s q x y := by
  have h := a.limits.1
  have hs := a.limits.2.side
  have lp := p.first.here.pos hs
  have l := p.less
  have u := p.more
  have back (n : Nat) (en : Touch s q (x+1) (y+1) n) : Right s q x y (arm q n) := by
    have := en.pos hs
    unfold Right
    rw [show leg q (arm q n)=n by cases q <;> simp [leg,arm] <;> omega]
    exact en
  have south (n) (v : Pier.Hit s q x y n false) (r : Right s q x y n) : South s q x y n := by
    rcases h.white v with ⟨e,_⟩|⟨_,t⟩
    · exact e
    exact False.elim (t.no_right r)
  apply tie (P:=Right s q x y) h hi hk hj _ _ (back _ p.first.here)
    (back _ p.middle.here) (back _ p.last.here)
  · exact fun _ _ v w r t => h.unique_south v w (south _ v r) (south _ w t)
  all_goals cases q <;> simp [arm] <;> omega

theorem tie_right (a : Tip s q x y) (p : Stripe s q (x+1) y i k j)
    (hi : R s q x y i) (hk : R s q x y k) (hj : R s q x y j) : Tie s q (x+1) (y-1) := by
  have h := a.limits.2
  have hs := h.side
  have lp := p.first.here.pos hs
  have l := p.less
  have u := p.more
  have back (n : Nat) (en : Touch s q (x+1) (y+1) n) : North s q (x+1) (y-1) (leg q n) := by
    have := en.pos hs
    unfold North
    rw [show arm q (leg q n)=n by cases q <;> simp [leg,arm] <;> omega,
      show y-1+2=y+1 by omega]
    exact en
  have west (n) (v : Pier.Hit s q (x+1) (y-1) n false)
      (r : North s q (x+1) (y-1) n) : West s q (x+1) (y-1) n := by
    rcases h.white v with ⟨e,_⟩|⟨_,t⟩
    · exact False.elim (e.no_north r)
    exact t
  unfold R at hi hk hj
  rw [←show y-1+1=y by omega] at hi hk hj
  apply tie (P:=North s q (x+1) (y-1)) h hi hk hj _ _ (back _ p.first.here)
    (back _ p.middle.here) (back _ p.last.here)
  · exact fun _ _ v w r t => h.unique_west v w (west _ v r) (west _ w t)
  all_goals cases q <;> simp [leg] <;> omega

end LangtonsAnt.Basin.Weir
