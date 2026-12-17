import BasinMillSigned

/-!
# Fourth free odd query for every saturated run of length 5 mod 3

Use the leftmost five lows for q=false and the rightmost five
for q=true. Keep the whole line as the reference in both bonus
predicates, so a successor anywhere in it is ineligible.
-/
namespace LangtonsAnt.Basin.Mill
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice Headgate

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}


theorem eastEnd (a : Line s false x r m) (hm : m=5+3*d)
    (u : ¬Row s false (x+1) (r+2) m (Dike.peaks m+1)) :
    Credit 4 (Bonus s false x r m) := by
  obtain ⟨b,d,e,_⟩ := signed (a:=0) (b:=d) (z:=x) (runOf a) (by omega) (by omega) u
  have t := a.tip (t:=x) (by omega) (by omega)
  have c := a.tip (t:=x+2) (by omega) (by omega)
  have f := a.tip (t:=x+3) (by omega) (by omega)
  have p : East s false (x+2) (r-(x+2)) := by
    rcases Levee.status c.limits.1 with ⟨_,y⟩|⟨z,_⟩|⟨z,_⟩
    · exact y
    all_goals omega
  obtain ⟨y,z⟩ := Headgate.east c p
  rw [show x+2-1=x+1 by omega] at z
  have free : EndFree s false x (r-x) := by
    change ¬At s false (x-1) (r-x+1)
    rw [show r-x+1=r-(x-1) by omega]
    exact a.west
  have next : NextLow false x (x+1) := by simp [NextLow,lead]
  obtain ⟨i,g⟩ := Cove.select a (by omega)
  have first := packed t next g (by omega) (by omega) (by omega) (by omega) (outer t free) z b
  have occ : At s false (x+3+1) (r-(x+3)-1) := by
    rw [show r-(x+3)-1=r-(x+3+1) by omega]
    exact a.chain.low _ (by omega) (by omega)
  have last := two (Levee.right_load f occ)
  have n : NextLow false (x+2) (x+3) := by simp [NextLow,lead];omega
  have center : Pay s false x r m (x+2) 1 :=
    one c n (fun _ h => internal h n (by omega) (by omega) (by omega) (by omega)) y last d
  exact merge first center (by omega)

theorem westEnd (a : Line s true x r m) (hm : m=5+3*d)
    (hw : w=x+↑(3*d))
    (u : ¬Row s true (x+1) (r+2) m (Dike.peaks m+1)) :
    Credit 4 (Bonus s true x r m) := by
  obtain ⟨d,b,_,e⟩ := signed (a:=d) (b:=0) (z:=w) (runOf a) (by omega) hw u
  have t := a.tip (t:=w+4) (by omega) (by omega)
  have c := a.tip (t:=w+2) (by omega) (by omega)
  have f := a.tip (t:=w+1) (by omega) (by omega)
  have p : Westward s true (w+2+1) (r-(w+2)-1) := by
    rw [show w+3=w+2+1 by omega,show r-(w+2+1)=r-(w+2)-1 by omega] at e
    rcases Levee.status c.limits.2 with ⟨z,_⟩|⟨z,_⟩|⟨_,y⟩
    · omega
    · omega
    exact y
  obtain ⟨y,z⟩ := Headgate.west c p
  rw [show w+2+1=w+3 by omega] at z
  have free : EndFree s true (w+4) (r-(w+4)) := by
    change ¬At s true (w+4+1) (r-(w+4)-1)
    rw [show w+4+1=x+m by omega,show r-(w+4)-1=r-(x+m) by omega]
    exact a.east
  have next : NextLow true (w+4) (w+3) := by simp [NextLow,lead];omega
  obtain ⟨i,g⟩ := Cove.select a (by omega)
  have first := packed t next g (by omega) (by omega) (by omega) (by omega) (outer t free) z b
  have occ : At s true (w+1-1) (r-(w+1)+1) := by
    rw [show r-(w+1)+1=r-(w+1-1) by omega]
    exact a.chain.low _ (by omega) (by omega)
  have last := two (Levee.left_load f occ)
  have n : NextLow true (w+2) (w+1) := by simp [NextLow,lead];omega
  have center : Pay s true x r m (w+2) 1 :=
    one c n (fun _ h => internal h n (by omega) (by omega) (by omega) (by omega)) y last d
  exact merge first center (by omega)

end LangtonsAnt.Basin.Mill
