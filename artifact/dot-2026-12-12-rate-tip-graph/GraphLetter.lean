import GraphMirror

/-!
# Reading the same compressed successor on the actual and the canonical run
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

variable {m i n : Nat} {s t : State} {X Y Z W : Int} {a : Letter}

theorem within {p : Nat × Nat} (h : p∈triangle m) : p.1+p.2≤m := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [triangle,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hj
      dsimp only;omega
    exact Nat.le_succ_of_le (ih h)

theorem same_pack {α : Type} {f g : α → Bool} {ps : List α}
    (h : ∀ p∈ps, f p=g p) : pack f ps=pack g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [pack,pack,h p (by simp),ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem address_eq (hm : 0<m) (e : Mirror m s t X Y) (i : Nat) :
    address m t (↑i) (-↑i)=address m s (X+i) (Y-i) := by
  rw [address,address,Prod.mk.injEq]
  constructor
  · rw [e.pos];dsimp only;omega
  unfold code crop
  apply same_pack
  intro p hp
  have hb := within hp
  have hq := e.ink (↑i-p.1,-↑i+p.2) (by dsimp only;omega)
  dsimp only at hq
  rw [show X+(↑i-↑p.1)=X+↑i-↑p.1 by omega,
      show Y+(-↑i+↑p.2)=Y-↑i+↑p.2 by omega] at hq
  exact hq

theorem normalized (h : Interval m false s X Y) (hm : 0<m) :
    address m (sample m (address m s X Y)).s 0 0=address m s X Y := by
  have e := from_actual h hm (.add h .empty) (Nat.zero_le _)
  simpa only [run_zero,Int.natCast_zero,Int.neg_zero,Int.add_zero,Int.sub_zero]
    using address_eq hm e 0

def label (m : Nat) (s : State) (X Y : Int) (i : Nat) : Letter :=
  address m (run s (ticks m i)) (X+i) (Y-i)

theorem label_zero (m : Nat) (s : State) (X Y : Int) : label m s X Y 0=address m s X Y := by
  simp [label,ticks]

theorem label_succ (m : Nat) (s : State) (X Y : Int) (i : Nat) :
    label m (run s (ticks m 1)) (X+1) (Y-1) i=label m s X Y (i+1) := by
  unfold label
  rw [←run_add,←ticks_add,Nat.add_comm 1 i,
    show X+1+↑i=X+↑(i+1) by omega,show Y-1-↑i=Y-↑(i+1) by omega]

theorem label_same (hm : 0<m) (p : Trail m false s X Y n) (hi : 2*i<n) :
    label m (sample m (address m s X Y)).s 0 0 i=label m s X Y i := by
  have he := from_actual (first p (by omega)) hm p (j:=ticks m i)
    (Nat.mul_le_mul_left _ (Nat.le_of_lt hi))
  unfold label
  rw [Int.zero_add,Int.zero_sub]
  exact address_eq hm he i

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.within
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.same_pack
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.address_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.normalized
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.label_succ
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.label_same
