import BasinLaceShape
import BasinBlock

/-!
# Two remote heights separated from a core of four

The compact two-color barrier remains unchanged. Shortening the
test requires checking that all its core launches are within three
columns; a successful west return cannot stand in for this check.
-/
namespace LangtonsAnt.Basin.Lace

variable {s : State} {N t m f : Nat} {X Y r z : Int} {a : Bool} {b : Board}
  {p : Point} {d : Direction} {bank : List Nat}

def quiet (bank : List Nat) : Nat → Nat → Point → Direction → Bool
  | 0, _, _, _ => false
  | k+1, m, p, d =>
    if p.1<0 then bank.contains m
    else if p.1=0 ∧ (p.2 = -1 ∨ p.2=4) then true
    else decide (Frame p ∧ p.1<3 ∧ (p.1=0 → 0≤p.2 ∧ p.2≤3)) &&
      let e := turn (m.testBit (slot p)) d
      quiet bank k (m ^^^ 2^slot p) (move p e) e

def Compatible (bank : List Nat) (a : Int) : Bool :=
  bank.contains 0 && bank.all fun m => (List.range 4).all fun i =>
    if (i:Int)%2=a then quiet bank 14 m (0,(i:Int)) .east else true


theorem quiet_returns (he : X+3≤(run s N).pos.1)
    (ho : Apart r) (hs : Islands s N X Y r)
    (hk : quiet bank f m p d=true) (h : Log s N X Y t p d b) (hb : Guard r a m b) :
    Return s N X (Kept X Y r bank) t := by
  induction f generalizing t m p d b with
  | zero => simp [quiet] at hk
  | succ f ih =>
    rw [quiet] at hk
    split at hk
    · rename_i hw
      exact h.save hw (by simpa using hk) hb
    split at hk
    · rename_i hh
      have hv := hs _ (Tier.mark h (by omega) hh.1)
      unfold Apart at ho
      omega
    rw [Bool.and_eq_true,decide_eq_true_eq] at hk
    have hm := hk.1.1
    have hz : ¬AtPair r p := by
      have := hk.1.2.2
      unfold Apart at ho
      intro ht
      rcases ht with rfl|rfl <;> simp at this <;> omega
    have hc : b p=m.testBit (slot p) := by
      rw [hb p hm.1,ite_eq_right hz,tint,ite_eq_left hm]
    obtain ⟨u,hu,ht,hw,hr⟩ := ih hk.2 (tick h he hc hk.1.2.1) (hb.update hm hz)
    exact ⟨u,by omega,ht,hw,hr⟩


theorem distant_returns (he : X+3≤(run s N).pos.1)
    (ho : Apart r) (hs : Islands s N X Y r)
    (hm : m∈bank) (h : Log s N X Y t (0,z) .east b)
    (hb : Guard r a m b) (hz : AtPair r (0,z)) :
    Return s N X (Kept X Y r bank) t := by
  have hc : b (0,z)=a := by rw [hb _ (by simp),ite_eq_left hz]
  let w := partnerHeight z a
  have hne : z≠w := by unfold w partnerHeight;split <;> omega
  have h1 : Log s N X Y (t+1) (0,w) (turn a .east) (flip b (0,z)) := by
    have : move (0,z) (turn a .east)=(0,w) := by cases a <;> rfl
    rw [←this]; exact tick h he hc (by simp)
  have hw : AtPair r (0,w) := by
    have hh := hs _ (Tier.mark h1 (by omega) rfl)
    simp only [AtPair,Prod.mk.injEq,eq_self,true_and] at hz ⊢
    dsimp only at hh
    have : w=z-1 ∨ w=z+1 := by unfold w partnerHeight;split <;> omega
    unfold Apart at ho
    omega
  have hd : flip b (0,z) (0,w)=a := by
    rw [flip_other _ (by simp [Ne.symm hne]),hb _ (by simp),ite_eq_left hw]
  have h2 := tick h1 he hd (by simp)
  have hw2 : (move (0,w) (turn a (turn a .east))).1<0 := by cases a <;> simp [move,turn,Direction.left,Direction.right]
  obtain ⟨j,hj,hj',hwest,hb'⟩ := h2.save hw2 hm (hb.remote hz hw hne)
  exact ⟨j,by omega,hj',hwest,hb'⟩

theorem moated (hs : s.pos.1<X) (hc : Clear s X) (he : X+3≤(run s N).pos.1)
    (ho : Apart r) (hi : Islands s N X Y r)
    (hv : Compatible bank ((axisParity s-X-Y-1)%2)=true) : False := by
  simp only [Compatible,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  apply Tier.sweep (N:=N) hs (by omega) (Kept X Y r bank)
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
    have hj := hi _ (Tier.mark hh (by omega) rfl)
    dsimp only at hj
    simp only [AtPair,Prod.mk.injEq,eq_self,true_and] at hq
    have ha := east_parity hx hd
    have hj' : (j.toNat:Int)=j := by omega
    have hp : j%2=(axisParity s-X-Y-1)%2 := by unfold j; omega
    have hk := hv.2 m hm j.toNat (by omega)
    rw [hj',ite_eq_left hp] at hk
    exact quiet_returns he ho hi hk hh hb


def Small : Prop := Compatible small0 0=true ∧ Compatible small1 1=true

theorem six_band (tab : Small) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+3≤(run s N).pos.1) (hl : Many s N X 6) (hu : ¬Many s N X 7) :
    ∃ L, Band s N X L 5 := by
  rcases islands_or_band hs hc he hl hu with h|⟨Y,r,ho,hi⟩
  · exact h
  exfalso
  rcases show (axisParity s-X-Y-1)%2=0 ∨ (axisParity s-X-Y-1)%2=1 by omega with h|h
  · exact moated (bank:=small0) hs hc he ho hi (by rw [h];exact tab.1)
  · exact moated (bank:=small1) hs hc he ho hi (by rw [h];exact tab.2)

end LangtonsAnt.Basin.Lace
