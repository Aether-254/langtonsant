import GraphEdge

/-!
# Composing every successful edge on one and the same physical board
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

variable {m n : Nat} {s : State} {X Y : Int} {a b : Letter}

theorem walk_actual (hm : 0<m) (h : Interval m false s X Y) :
    walk m n (address m s X Y)=some b ↔
      Trail m false s X Y (2*n+1) ∧ label m s X Y n=b := by
  induction n generalizing s X Y with
  | zero =>
    rw [walk,label_zero]
    exact ⟨fun he => ⟨.add h .empty,Option.some.inj he⟩,fun e => congrArg some e.2⟩
  | succ n ih =>
    rw [walk,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,ha,hb⟩
      obtain ⟨p,rfl⟩ := (arc_actual h hm).mp ha
      have q := shift p (i:=1) (by decide)
      obtain ⟨r,hr⟩ := (ih (first q (by decide))).mp hb
      have hp := join p (by decide : 2*1≤3) r
      rw [show 2*1+(2*n+1)=2*(n+1)+1 by omega] at hp
      rw [Int.natCast_one,label_succ] at hr
      exact ⟨hp,hr⟩
    rintro ⟨p,hp⟩
    refine ⟨label m s X Y 1,(arc_actual h hm).mpr ⟨truncate p (by omega),rfl⟩,?_⟩
    have q := shift p (i:=1) (by omega)
    rw [show 2*(n+1)+1-2*1=2*n+1 by omega] at q
    apply (ih (first q (by omega))).mpr
    exact ⟨q,by rw [Int.natCast_one,label_succ];exact hp⟩

theorem path (hm : 0<m) (hn : 0<n) (h : walk m n a=some b) :
    address m (sample m a).s 0 0=a ∧
    Trail m false (sample m a).s 0 0 (2*n+1) ∧ label m (sample m a).s 0 0 n=b := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨ha,he⟩ := initial h
    exact ⟨ha,(walk_actual hm he).mp (by rw [ha];exact h)⟩

theorem slots_pos (hm : 0<m) : 0<slots m :=
  Nat.mul_pos (by omega) (Nat.two_pow_pos _)

theorem survives (hm : 0<m) (h : walk m (slots m) a=some b) :
    Bounded m a ∧ Infinite m (sample m a).s 0 0 := by
  obtain ⟨ha,p,_⟩ := path hm (slots_pos hm) h
  exact ⟨ha ▸ (code_address (first p (by omega)) hm).1,
    perpetual_trail p hm (by omega)⟩

theorem path_iff (hm : 0<m) :
    Occurs m ↔ ∃ a : Letter, Bounded m a ∧ (walk m (slots m) a).isSome=true := by
  constructor
  · intro h
    obtain ⟨s,X,Y,p⟩ := h.trail (2*slots m)
    have he := first p (by omega)
    exact ⟨_,(code_address he hm).1,Option.isSome_iff_exists.mpr
      ⟨_,(walk_actual hm he).mpr ⟨p,rfl⟩⟩⟩
  rintro ⟨a,_,ha⟩
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ha
  exact ⟨_,_,sample_legit m a,(survives hm hb).2.signal.2⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.walk_actual
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.path
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.slots_pos
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.survives
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.path_iff
