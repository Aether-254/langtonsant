import BasinBarrier

/-!
# A launch from the separate pair flips both sites and returns
-/
namespace LangtonsAnt.Basin

variable {s : State} {N t m : Nat} {X Y r z w : Int} {a : Bool} {b : Board}
  {bank : List Nat}

def partnerHeight (z : Int) (a : Bool) := if a then z+1 else z-1

theorem Guard.remote (h : Guard r a m b)
    (hz : AtPair r (0,z)) (hw : AtPair r (0,w)) (hne : z≠w) :
    Guard r (!a) m (flip (flip b (0,z)) (0,w)) := by
  have he : ∀ q, AtPair r q ↔ q=(0,z) ∨ q=(0,w) := by
    intro q
    simp only [AtPair,Prod.mk.injEq,eq_self,true_and] at hz hw
    simp only [AtPair,Prod.ext_iff]
    omega
  intro q hq
  rw [flip,flip,h q hq]
  by_cases h1 : q=(0,z)
  · simp [h1,hne,hz]
  by_cases h2 : q=(0,w)
  · simp [h2,hw,Ne.symm hne]
  simp [h1,h2,he]

theorem distant_returns (he : X+9≤(run s N).pos.1)
    (ho : Apart r) (hs : Islands s N X Y r)
    (hm : m∈bank) (h : Log s N X Y t (0,z) .east b)
    (hb : Guard r a m b) (hz : AtPair r (0,z)) :
    Return s N X (Kept X Y r bank) t := by
  have hc : b (0,z)=a := by rw [hb _ (by simp),ite_eq_left hz]
  let w := partnerHeight z a
  have hne : z≠w := by unfold w partnerHeight;split <;> omega
  have h1 : Log s N X Y (t+1) (0,w) (turn a .east) (flip b (0,z)) := by
    have : move (0,z) (turn a .east)=(0,w) := by cases a <;> rfl
    rw [←this]; exact h.on he hc (by simp)
  have hw : AtPair r (0,w) := by
    have hh := hs _ (h1.hit he rfl)
    simp only [AtPair,Prod.mk.injEq,eq_self,true_and] at hz ⊢
    dsimp only at hh
    have : w=z-1 ∨ w=z+1 := by unfold w partnerHeight;split <;> omega
    unfold Apart at ho
    omega
  have hd : flip b (0,z) (0,w)=a := by
    rw [flip_other _ (by simp [Ne.symm hne]),hb _ (by simp),ite_eq_left hw]
  have h2 := h1.on he hd (by simp)
  have hw2 : (move (0,w) (turn a (turn a .east))).1<0 := by cases a <;> simp [move,turn,Direction.left,Direction.right]
  obtain ⟨j,hj,hj',hwest,hb'⟩ := h2.save hw2 hm (hb.remote hz hw hne)
  exact ⟨j,by omega,hj',hwest,hb'⟩

theorem moated (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (ho : Apart r) (hi : Islands s N X Y r)
    (hv : Compatible bank ((axisParity s-X-Y-1)%2)=true) : False := by
  simp only [Compatible,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  apply blockade hs he (Kept X Y r bank)
  · refine ⟨0,by simpa using hv.1,false,?_⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    simp [view,hc _ hx,tint]
  · rintro a b ⟨m,hm,u,ha⟩ hab
    refine ⟨m,hm,u,?_⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha q hq
  · rintro t ht hx hd ⟨m,hm,a,hb⟩
    let j := (run s t).pos.2-Y
    have hh : Log s N X Y t (0,j) .east (view (run s t).board X Y) := by
      refine ⟨ht,?_,hd,fun _ => rfl⟩
      apply Prod.ext <;> dsimp [vec,j] <;> omega
    by_cases hq : AtPair r (0,j)
    · exact distant_returns he ho hi hm hh hb hq
    have hj := hi _ (hh.hit he rfl)
    dsimp only at hj
    simp only [AtPair,Prod.mk.injEq,eq_self,true_and] at hq
    have ha := east_parity hx hd
    have hj' : (j.toNat:Int)=j := by omega
    have hp : j%2=(axisParity s-X-Y-1)%2 := by unfold j; omega
    have hk := hv.2 m hm j.toNat (by omega)
    rw [hj',ite_eq_left hp] at hk
    exact quiet_returns he ho hi hk hh hb

end LangtonsAnt.Basin
