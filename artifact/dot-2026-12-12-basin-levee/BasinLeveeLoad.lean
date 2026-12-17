import BasinLeveeBefore

/-!
# A four-visit peak passes the request to the opposite junction

The return loop endpoint opposite the demand reads black
and is not one of the three demand visits. At least one of
the other two demand visits must read white as well. A pair
of black reads would force an additional white between them.
Thus three distinct times use the opposite junction.
-/
namespace LangtonsAnt.Basin.Levee
open Grid Cone Cape Pier Jetty Buoy Weir

def Triple (s : State) (q : Bool) (x y : Int) (side : Bool) : Prop :=
  ∃ i k j, i<k ∧ k<j ∧
    (Touch s q (x+1) (y+1) i ∧ Via s q x y side i) ∧
    (Touch s q (x+1) (y+1) k ∧ Via s q x y side k) ∧
    (Touch s q (x+1) (y+1) j ∧ Via s q x y side j)

variable {s : State} {q side : Bool} {x y : Int} {i k j n m t : Nat}

theorem Claim.pass (d : Claim s q x y side t i k j) (a : Tip s q x y)
    (pair : Load s q x y (!side)) (h : ¬Five s q x y) :
    Triple s q x y (!side) := by
  have wi := d.before a pair h
  let n := endAt q (!side) t
  obtain ⟨p,v,ne⟩ := d.partner
  have dark : readColor s n=true := by
    cases c : readColor s n
    · exact False.elim (ne ⟨wi,c⟩)
    rfl
  have ng : ¬Via s q x y side n := by
    intro u
    have eq := both a p u v
    change readColor s n=false at eq
    rw [dark] at eq
    contradiction
  have ex := d.outside ng
  have l := d.less
  have b := d.more
  let P := fun z => Touch s q (x+1) (y+1) z ∧ Via s q x y (!side) z
  have pi : P i := ⟨d.early,lit a d.early d.first_leg wi⟩
  have pn : P n := ⟨p,v⟩
  cases e : readColor s k
  · have pk : P k := ⟨d.middle,lit a d.middle d.next_leg e⟩
    exact Weir.sort pi pn pk (by omega) (by omega) (by omega)
  cases f : readColor s j
  · have pj : P j := ⟨d.late,lit a d.late d.last_leg f⟩
    exact Weir.sort pi pn pj (by omega) (by omega) (by omega)
  have mid : Pier.Hit s q (x+1) y k true := ⟨d.middle,e⟩
  obtain ⟨z,_,_,r⟩ := mid.between ⟨d.late,f⟩ b
  have dn : n≠z := by
    intro ez
    have u := r.color
    rw [←ez,dark] at u
    contradiction
  exact False.elim (h (five d p r.here ex (by omega) dn))

theorem tie_left (a : Tip s q x y) (p : Triple s q x y true)
    : Tie s q x y := by
  have h := a.limits.1
  have hs := a.limits.2.side
  obtain ⟨i,k,j,l,u,⟨ei,hi⟩,⟨ek,hk⟩,⟨ej,hj⟩⟩ := p
  have lp := ei.pos hs
  have back (n : Nat) (en : Touch s q (x+1) (y+1) n) : Right s q x y (arm q n) := by
    have := en.pos hs
    unfold Right
    rw [show leg q (arm q n)=n by cases q <;> simp [leg,arm] <;> omega]
    exact en
  have south (n) (v : Pier.Hit s q x y n false) (r : Right s q x y n) : South s q x y n := by
    rcases h.white v with ⟨e,_⟩|⟨_,t⟩
    · exact e
    exact False.elim (t.no_right r)
  apply tie (P:=Right s q x y) h hi hk hj _ _ (back _ ei)
    (back _ ek) (back _ ej)
  · exact fun _ _ v w r t => h.unique_south v w (south _ v r) (south _ w t)
  all_goals cases q <;> simp [arm] <;> omega

theorem tie_right (a : Tip s q x y) (p : Triple s q x y false)
    : Tie s q (x+1) (y-1) := by
  have h := a.limits.2
  have hs := h.side
  obtain ⟨i,k,j,l,u,⟨ei,hi⟩,⟨ek,hk⟩,⟨ej,hj⟩⟩ := p
  have lp := ei.pos hs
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
  simp only [Via,Bool.false_eq_true,ite_false,R] at hi hk hj
  rw [←show y-1+1=y by omega] at hi hk hj
  apply tie (P:=North s q (x+1) (y-1)) h hi hk hj _ _ (back _ ei)
    (back _ ek) (back _ ej)
  · exact fun _ _ v w r t => h.unique_west v w (west _ v r) (west _ w t)
  all_goals cases q <;> simp [leg] <;> omega

end LangtonsAnt.Basin.Levee
