import GraphPath

/-!
# Exact collision and loop realization at the physical origin
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

def index (m : Nat) (a : Letter) := a.2+a.1*2^area (m-1)

variable {m i k n : Nat} {s t : State} {X Y Z W : Int} {a b : Letter}

theorem index_lt (ha : Bounded m a) : index m a < slots m := by
  have he := Nat.mul_le_mul_right (2^area (m-1)) ha.1
  rw [Nat.succ_mul] at he
  have hh := ha.2
  unfold index slots
  omega

theorem index_inj (ha : Bounded m a) (hb : Bounded m b)
    (he : index m a=index m b) : a=b := by
  have hx := congrArg (· / 2^area (m-1)) he
  have hy := congrArg (· % 2^area (m-1)) he
  have hp : 0<2^area (m-1) := Nat.two_pow_pos _
  simp only [index,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt ha.2,
    Nat.div_eq_of_lt hb.2,Nat.zero_add] at hx
  simp only [index,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha.2,
    Nat.mod_eq_of_lt hb.2] at hy
  exact Prod.ext hx hy

theorem equal_key (hm : 0<m) (hs : Interval m false s X Y) (ht : Interval m false t Z W)
    (h : address m s X Y=address m t Z W) :
    key (m-1) s X Y=key (m-1) t Z W := by
  have hp := (code_address hs hm).2
  have hq := (code_address ht hm).2
  rw [h] at hp
  have he : number s Y=number t W := by
    unfold number;rw [hp,hq];dsimp only;omega
  have hc : code m s X Y=code m t Z W := congrArg Prod.snd h
  unfold key;rw [he]
  exact congrArg (· + number t W*2^area (m-1)) hc

theorem loop_actual (hm : 0<m) (hk : 0<k) (h : Interval m false s X Y)
    (he : walk m k (address m s X Y)=some (address m s X Y)) :
    Infinite m s X Y ∧ HighwayFrom s 0 (ticks m k) (k,-(k:Int)) := by
  obtain ⟨p,hp⟩ := (walk_actual hm h).mp he
  have q := first (shift p (i:=k) (by omega)) (by omega)
  have hh := Fringe.pump p hm hk (by omega) (equal_key hm h q hp.symm)
  have hv : HighwayFrom s (ticks m 0) (ticks m k) (k,-(k:Int)) := by
    simpa only [ticks,Nat.mul_zero] using hh
  exact ⟨keep p hk (by omega) hv,hh⟩

theorem loop_model (hm : 0<m) (hk : 0<k) (he : walk m k a=some a) :
    Bounded m a ∧ (box m (harvest m a)).Legit ∧
      (∀ j, (box m (harvest m a)).front j ↔ (j+1)%delay m=0) ∧
      HighwayFrom (harvest m a).toState 0 (delay m*(2*k)) (k,-(k:Int)) := by
  obtain ⟨ha,p,_⟩ := path hm hk he
  have hs := first p (by omega)
  obtain ⟨h,hg⟩ := loop_actual hm hk hs (by rw [ha];exact he)
  have hf : box m (harvest m a)=sample m a := box_model _ _ _
  change Bounded m a ∧ _ ∧ _ ∧ HighwayFrom (box m (harvest m a)).s _ _ _
  rw [hf]
  exact ⟨ha ▸ (code_address hs hm).1,sample_legit _ _,signal_zero h.signal.1 h.signal.2,hg⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.index_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.index_inj
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.equal_key
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.loop_actual
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.loop_model
