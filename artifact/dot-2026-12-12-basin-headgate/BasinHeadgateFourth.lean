import BasinHeadgateRigidity

/-!
# The two disjoint hub charges for a tight five-run

For q=false the first and third low columns supply the two
hub demands. For q=true use the fifth and third low columns.
The downline neighbor in each case is read at most three times
at its peak; the outside one has three obliged exits and the
inside one has two.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

theorem right (a : Line s false x r 5)
    (u : ¬Row s false (x+1) (r+2) 5 17) :
    Credit 4 (Bonus s false x r 5) := by
  obtain ⟨b,d,e,_⟩ := restrictions (line a) u
  have t := a.tip (t:=x) (by omega) (by omega)
  have c := a.tip (t:=x+2) (by omega) (by omega)
  have f := a.tip (t:=x+3) (by omega) (by omega)
  have p : East s false (x+2) (r-(x+2)) := by
    rcases Levee.status c.limits.1 with ⟨_,y⟩|⟨z,_⟩|⟨z,_⟩
    · exact y
    all_goals omega
  obtain ⟨y,z⟩ := east c p
  rw [show x+2-1=x+1 by omega] at z
  have free : EndFree s false x (r-x) := by
    change ¬At s false (x-1) (r-x+1)
    rw [show r-x+1=r-(x-1) by omega]
    exact a.west
  have next : NextLow false x (x+1) := by simp [NextLow,lead]
  obtain ⟨i,g⟩ := Cove.select a (by decide)
  have first := packed t next g (by omega) (by omega) (by omega) (by omega) (outer t free) z b
  have occ : At s false (x+3+1) (r-(x+3)-1) := by
    rw [show r-(x+3)-1=r-(x+3+1) by omega]
    exact a.chain.low _ (by omega) (by omega)
  have last := two (Levee.right_load f occ)
  have n : NextLow false (x+2) (x+3) := by simp [NextLow,lead];omega
  have center : Pay s false x r 5 (x+2) 1 :=
    one c n (fun _ h => internal h n (by omega) (by omega) (by omega) (by omega)) y last d
  exact merge first center (by omega)

theorem left (a : Line s true x r 5)
    (u : ¬Row s true (x+1) (r+2) 5 17) :
    Credit 4 (Bonus s true x r 5) := by
  obtain ⟨d,b,_,e⟩ := restrictions (line a) u
  have t := a.tip (t:=x+4) (by omega) (by omega)
  have c := a.tip (t:=x+2) (by omega) (by omega)
  have f := a.tip (t:=x+1) (by omega) (by omega)
  have p : Westward s true (x+2+1) (r-(x+2)-1) := by
    rw [show x+3=x+2+1 by omega,show r-(x+2+1)=r-(x+2)-1 by omega] at e
    rcases Levee.status c.limits.2 with ⟨z,_⟩|⟨z,_⟩|⟨_,y⟩
    · omega
    · omega
    exact y
  obtain ⟨y,z⟩ := west c p
  rw [show x+2+1=x+3 by omega] at z
  have free : EndFree s true (x+4) (r-(x+4)) := by
    change ¬At s true (x+4+1) (r-(x+4)-1)
    rw [show x+4+1=x+↑(5:Nat) by omega,show r-(x+4)-1=r-(x+↑(5:Nat)) by omega]
    exact a.east
  have next : NextLow true (x+4) (x+3) := by simp [NextLow,lead];omega
  obtain ⟨i,g⟩ := Cove.select a (by decide)
  have first := packed t next g (by omega) (by omega) (by omega) (by omega) (outer t free) z b
  have occ : At s true (x+1-1) (r-(x+1)+1) := by
    rw [show r-(x+1)+1=r-(x+1-1) by omega]
    exact a.chain.low _ (by omega) (by omega)
  have last := two (Levee.left_load f occ)
  have n : NextLow true (x+2) (x+1) := by simp [NextLow,lead];omega
  have center : Pay s true x r 5 (x+2) 1 :=
    one c n (fun _ h => internal h n (by omega) (by omega) (by omega) (by omega)) y last d
  exact merge first center (by omega)

end LangtonsAnt.Basin.Headgate
