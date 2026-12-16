import FringeCompare

/-!
# Compressed key comparison through the first controlled interval
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

def slots (m : Nat) := (m+1)/2 * 2^area (m-1)

variable {m j : Nat} {s t z : State} {X Y Z W : Int}

theorem key_bound (h : Interval m false s X Y) (hm : 0<m) :
    key (m-1) s X Y<slots m := by
  obtain ⟨i,hi,hd⟩ := eastern_index h hm
  have ha : number s Y+1≤(m+1)/2 := by unfold number;rw [hd];dsimp only;omega
  have ht := Nat.mul_le_mul_right (2^area (m-1)) ha
  have hb := pack_limit (s:=s) (X:=X) (Y:=Y) (m:=m-1)
  rw [Nat.succ_mul] at ht
  unfold key slots
  omega

theorem same_image (hs : Interval m false s X Y) (ht : Interval m false t Z W)
    (hm : 0<m) (he : key (m-1) s X Y=key (m-1) t Z W) :
    ∃ d : Nat, s.pos=(X,Y+↑d) ∧ t.pos=(Z,W+↑d) ∧ image m d s X Y=image m d t Z W := by
  have hu := congrArg (· / 2^area (m-1)) he
  have hv := congrArg (· % 2^area (m-1)) he
  have hp : 0<2^area (m-1) := Nat.two_pow_pos _
  simp only [key,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt pack_limit,Nat.zero_add] at hu
  simp only [key,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt pack_limit] at hv
  obtain ⟨i,hi,hs⟩ := eastern_index hs hm
  obtain ⟨k,hk,ht⟩ := eastern_index ht hm
  unfold number at hu
  rw [hs,ht] at hu
  dsimp only at hu
  have : i=k := by omega
  subst k
  refine ⟨_,hs,ht,?_⟩
  unfold image code crop;rw [hv]

theorem Mirror.clasp (hs : Mirror m s z X Y) (ht : Mirror m t z Z W) :
    AgreesBelow (W-Z+↑m-1) (rotateState .east t)
      (translate (W-Y,X-Z) (rotateState .east s)) := by
  have he := hs.pos.symm.trans ht.pos
  rw [Prod.mk.injEq] at he
  constructor
  · simp only [rotateState,rotatePoint,translate,addPoint,Prod.mk.injEq]
    omega
  · exact congrArg (rotateDir .east) (ht.dir.symm.trans hs.dir)
  intro p hp
  simp only [weight,rotateState,rotatePoint,inverseRotation,translate,subPoint] at hp ⊢
  let a : Point := (-p.2-Z,p.1-W)
  have ha : a.2-a.1<↑m := by unfold a;dsimp only;omega
  have h := (ht.ink a ha).symm.trans (hs.ink a ha)
  unfold a at h
  dsimp only at h
  rwa [show Z+(-p.2-Z)= -p.2 by omega,show W+(p.1-W)=p.1 by omega,
       show X+(-p.2-Z)= -(p.2-(X-Z)) by omega,show Y+(p.1-W)=p.1-(W-Y) by omega] at h

/-- During this first interval the full guard is *not* inferred from
the smaller key. Both runs individually follow the same hardwired image. -/
theorem clasp (hs : Interval m false s X Y) (ht : Interval m false t Z W)
    (hm : 0<m) (he : key (m-1) s X Y=key (m-1) t Z W) (hj : j≤delay m) :
    AgreesBelow (W-Z+↑m-1) (rotateState .east (run t j))
      (translate (W-Y,X-Z) (rotateState .east (run s j))) := by
  obtain ⟨d,ha,hb,hc⟩ := same_image hs ht hm he
  have hj' : j≤delay m*1 := by omega
  have hu := mirror (.add hs .empty) (by decide) ha hj'
  have hv := mirror (.add ht .empty) (by decide) hb hj'
  rw [hc] at hu
  exact hu.clasp hv

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.key_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.same_image
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Mirror.clasp
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.clasp
