import PassageDiameter

/-!
# Uniform growth of the historical x interval

The initial interval need only cover the ink. The running head is
included automatically. An arbitrary prior observation T defines the
current box, and the charge coefficient uses the new interval length N,
not the absolute time T+N. No bound on the initial y extent is required.
-/
namespace LangtonsAnt.FinitePassage

theorem Witnessed.later {s : State} {T N : Nat}
    (h : Witnessed (run s T) N) : Witnessed s (T+N) := by
  obtain ⟨u,P,v,hp,ht,hv,hh,hc⟩ := h
  refine ⟨T+u,P,v,hp,by omega,hv,?_,?_⟩
  · intro n hn
    have hx := hh (n-T) (by omega)
    rw [←run_add,←run_add,show T+(n-T+P)=n+P by omega,show T+(n-T)=n by omega] at hx
    exact hx
  · intro j
    unfold readColor at *
    rw [Nat.add_assoc T u j,Nat.add_assoc,run_add s T,run_add s T]
    exact hc j

namespace Span

def edge (x : Nat → Int) (b : Int) : Nat → Int
  | 0 => max b (x 0)
  | t+1 => max (edge x b t) (x (t+1))

theorem edge_ge (x : Nat → Int) (b : Int) (t : Nat) : x t≤edge x b t := by
  cases t <;> rw [edge] <;> omega

theorem edge_initial (x : Nat → Int) (b : Int) (t : Nat) : b≤edge x b t := by
  induction t <;> rw [edge] <;> omega

theorem edge_window (x : Nat → Int) (b : Int) (T N : Nat) :
    ∃ i≤N, edge x b (T+N)=max (edge x b T) (x (T+i)) := by
  induction N with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    rw [Nat.add_zero]
    have := edge_ge x b T;omega
  | succ n ih =>
    obtain ⟨i,hi,he⟩ := ih
    rw [←Nat.add_assoc T n 1,edge]
    by_cases h : x (T+n+1)≤edge x b (T+n)
    · exact ⟨i,by omega,by omega⟩
    refine ⟨n+1,by omega,?_⟩
    rw [←Nat.add_assoc T n 1]
    omega

def eastEnd (s : State) (b : Int) (t : Nat) : Int :=
  edge (fun i => (run s i).pos.1) b t

def westEnd (s : State) (a : Int) (t : Nat) : Int :=
  -edge (fun i => -(run s i).pos.1) (-a) t

/-- Difference between extremal x coordinates; the number of integer
columns in the closed hull is one larger. -/
def width (s : State) (a b : Int) (t : Nat) : Nat :=
  (eastEnd s b t-westEnd s a t).toNat

theorem head (s : State) (a b : Int) (t : Nat) :
    westEnd s a t≤(run s t).pos.1 ∧ (run s t).pos.1≤eastEnd s b t := by
  have he := edge_ge (fun i => (run s i).pos.1) b t
  have hw := edge_ge (fun i => -(run s i).pos.1) (-a) t
  unfold westEnd eastEnd
  omega

theorem support {s : State} {a b : Int}
    (h : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b) (t : Nat) :
    ∀ p : Point, (run s t).board p=true → westEnd s a t≤p.1 ∧ p.1≤eastEnd s b t := by
  induction t with
  | zero =>
    intro p hp
    have hh := h p hp
    unfold eastEnd westEnd
    rw [edge,edge];omega
  | succ t ih =>
    intro p hp
    have hm : westEnd s a t≤p.1 ∧ p.1≤eastEnd s b t := by
      by_cases he : p=(run s t).pos
      · rw [he];exact head s a b t
      apply ih p
      change flip (run s t).board (run s t).pos p=true at hp
      rw [flip,ite_eq_right he] at hp;exact hp
    unfold eastEnd westEnd at *
    rw [edge,edge]
    omega

theorem width_window (s : State) (a b : Int) (T N : Nat) :
    ∃ i≤N, ∃ j≤N,
      width s a b (T+N)=width s a b T+
        (((run s (T+i)).pos.1-eastEnd s b T).toNat+
         (westEnd s a T-(run s (T+j)).pos.1).toNat) := by
  obtain ⟨i,hi,he⟩ := edge_window (fun t => (run s t).pos.1) b T N
  obtain ⟨j,hj,hw⟩ := edge_window (fun t => -(run s t).pos.1) (-a) T N
  have hh := head s a b T
  refine ⟨i,hi,j,hj,?_⟩
  unfold width eastEnd westEnd at *
  omega

/-- Joint charge for all new columns at either end in a time window.
The same estimate holds for new rows by turning the frame. -/
theorem width_growth {s : State} {a b : Int}
    (h : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b) {T N : Nat}
    (hn : ¬Witnessed s (T+N)) :
    recordCharge N*(width s a b (T+N)-width s a b T)≤N := by
  obtain ⟨i,hi,j,hj,he⟩ := width_window s a b T N
  have hw := interval_records (head s a b T) (support h T) (fun ht => hn ht.later) hi hj
  rw [he,Nat.add_sub_cancel_left,run_add,run_add]
  exact hw

end Span
end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.Witnessed.later
#print axioms LangtonsAnt.FinitePassage.Span.edge_window
#print axioms LangtonsAnt.FinitePassage.Span.support
#print axioms LangtonsAnt.FinitePassage.Span.width_window
#print axioms LangtonsAnt.FinitePassage.Span.width_growth
