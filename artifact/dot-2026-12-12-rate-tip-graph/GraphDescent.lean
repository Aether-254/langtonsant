import GraphDecision

/-!
# An exact bounded ranking dual, with no decrease required at sinks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

variable {m n : Nat} {a b : Letter} {r : Letter → Nat}

def Drops (m : Nat) (r : Letter → Nat) : Prop :=
  ∀ a b, arc m a=some b → r b<r a

/-- Number of transitions before the first failure, capped at the supplied
depth. This is total even on cyclic components. -/
def depth (m : Nat) : Nat → Letter → Nat
  | 0,_ => 0
  | n+1,a => match arc m a with
    | none => 0
    | some b => depth m n b+1

theorem depth_stop (h : walk m n a=none) :
    depth m n a<n ∧ depth m (n+1) a=depth m n a := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at h
    rw [depth,depth]
    cases he : arc m a with
    | none => simp
    | some b =>
      rw [he] at h
      obtain ⟨hk,hv⟩ := ih h
      dsimp only
      omega

theorem depth_drop (h : ∀ a, walk m n a=none) : Drops m (depth m n) := by
  intro a b he
  have hh := (depth_stop (h a)).2
  rw [depth,he] at hh
  exact Nat.lt_of_succ_le (Nat.le_of_eq hh)

theorem Drops.price (hr : Drops m r) (h : walk m n a=some b) : r b+n≤r a := by
  induction n generalizing a with
  | zero =>
    rw [walk] at h
    rw [Option.some.inj h];omega
  | succ n ih =>
    rw [walk,Option.bind_eq_some_iff] at h
    obtain ⟨u,ha,hb⟩ := h
    have := hr _ _ ha
    have := ih hb
    omega

theorem Drops.no_loop (hr : Drops m r) (hm : 0<m) : ¬Occurs m := by
  intro h
  obtain ⟨a,_,k,hk,_,he⟩ := (loop_iff hm).mp h
  have := hr.price he
  omega

theorem barrier_iff (hm : 0<m) (hn : 0<n) :
    Barrier m (2*n+1) ↔ ∀ a, walk m n a=none := by
  constructor
  · intro h a
    cases he : walk m n a with
    | none => rfl
    | some b => exact (h _ _ _ (path hm hn he).2.1).elim
  intro h s X Y p
  have hp : walk m n (address m s X Y)=some (label m s X Y n) :=
    (walk_actual hm (first p (by omega))).mpr ⟨p,rfl⟩
  rw [h] at hp
  contradiction

theorem rank_iff (hm : 0<m) (hn : 0<n) :
    Barrier m (2*n+1) ↔ ∃ r : Letter → Nat, (∀ a, r a<n) ∧ Drops m r := by
  rw [barrier_iff hm hn]
  constructor
  · intro h
    exact ⟨_,fun a => (depth_stop (h a)).1,depth_drop h⟩
  rintro ⟨r,hb,hr⟩ a
  cases he : walk m n a with
  | none => rfl
  | some b =>
    have := hr.price he
    have := hb a
    omega

theorem bounded_dual (hm : 0<m) :
    ¬Occurs m ↔ ∃ r : Letter → Nat, (∀ a, r a<slots m) ∧ Drops m r := by
  constructor
  · intro h
    apply (rank_iff hm (slots_pos hm)).mp
    intro s X Y p
    have hs : Infinite m s X Y := perpetual_trail p hm (by omega)
    exact h ⟨_,_,sample_legit _ _,(reseed hs hm).signal.2⟩
  exact fun ⟨_,_,hr⟩ => hr.no_loop hm

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.depth_stop
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.depth_drop
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.Drops.price
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.Drops.no_loop
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.barrier_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.rank_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.bounded_dual
