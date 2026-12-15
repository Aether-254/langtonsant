import RippleNorth
import RippleSouth

namespace LangtonsAnt.Ripple.Hunt
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem east_split (m n : Nat) :
    east (m+1) (n+1)=
      (hunt n (1,1) .north [((1,0),false),((0,0),true)] (m+1) (m+1) ||
       hunt n (1,-1) .south [((1,0),true),((0,0),true)] (m+2) m) := by
  simp only [east,hunt,peek]
  rfl

private theorem or_off {x y : Bool} (hx : x=false) (hy : y=false) : (x || y)=false :=
  by rw [hx,hy]; rfl

private theorem or_on {x y : Bool} (hx : x=true) : (x || y)=true :=
  by rw [hx]; rfl

theorem east_dead : east 4 23=false :=
  (east_split 3 22).trans (or_off after_north after_south)

theorem two_sides {m n N : Nat} (h : seek m m (n+1)=false) (g : seek m m n=true) :
    Enough m N ↔ n+3≤N := by
  constructor
  · intro he
    obtain ⟨a,b,ha,hb,hp,hk⟩ := seek_boards.mp g
    apply Classical.byContradiction
    intro neg
    exact hk ((optimal hb N).mp (he b hb) a ha (hp.limit (by omega)))
  · intro hN a ha
    rw [optimal ha N]
    exact fun b hb hp => (optimal ha (n+1+2)).mp (cutoff h ha) b hb (hp.limit (by omega))

theorem north_live :
    hunt 21 (1,1) .north [((1,0),false),((0,0),true)] 4 4=true := by decide +kernel

theorem east_live : east 4 22=true :=
  (east_split 3 21).trans (or_on north_live)

theorem budget5 (N : Nat) : Enough 5 N ↔ 26≤N :=
  two_sides (n:=23) ((fold 4 23).trans east_dead) ((fold 4 22).trans east_live)

end LangtonsAnt.Ripple.Hunt
