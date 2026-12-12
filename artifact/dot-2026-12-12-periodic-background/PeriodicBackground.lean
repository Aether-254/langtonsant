import WakeTransport

namespace LangtonsAnt.Wake

def Queried (s : State) (p : Point) : Prop :=
  ∃ n : Nat, (run s n).pos=p

def FirstQuery (s : State) (p : Point) (n : Nat) : Prop :=
  (run s n).pos=p ∧ ∀ j<n, (run s j).pos≠p

theorem first_query_exists {s : State} {p : Point} (h : Queried s p) :
    ∃ i : Nat, FirstQuery s p i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ j<n, (run s j).pos=p
    · obtain ⟨j,hjn,hjp⟩ := he
      exact ih j hjn hjp
    · exact ⟨n,hn,fun j hj hp=>he ⟨j,hj,hp⟩⟩

theorem FirstQuery.read_initial {s : State} {p : Point} {n : Nat}
    (hq : FirstQuery s p n) : readColor s n=s.board p := by
  unfold readColor
  rw [hq.1]
  have hn := hq.2
  clear hq
  induction n with
  | zero => rfl
  | succ k ih =>
    change flip (run s k).board (run s k).pos p = _
    rw [flip_other _ (Ne.symm (hn k (by omega)))]
    exact ih (fun j hj => hn j (by omega))

theorem FirstQuery.shift {s : State} {p v : Point} {T P i : Nat}
    (h : HighwayFrom s T P v) (hi : T≤i)
    (hclear : ∀ j<T+P, (run s j).pos≠addPoint p v)
    (hq : FirstQuery s p i) :
    FirstQuery s (addPoint p v) (i+P) := by
  refine ⟨(h i hi).1.trans (by rw [hq.1];rfl),?_⟩
  intro j hj
  by_cases hpre : j<T+P
  · exact hclear j hpre
  · intro he
    have ht := (h (j-P) (by omega)).1
    rw [show j-P+P=j by omega,he] at ht
    exact hq.2 (j-P) (by omega) (add_right_inj.mp ht.symm)

/-- Regardless of unknown distant ink, the part of the initial
background that will be queried is eventually translationally periodic.
No statement is made about the untouched cells. -/
theorem initial_background_on_trace {s : State} {T P : Nat} {v : Point} {a b : Int}
    (h : HighwayFrom s T P v) (hv : 0<linearForm a b v) :
    ∃ X : Int, ∀ p, X≤linearForm a b p →
      (Queried s p ↔ Queried s (addPoint p v)) ∧
      (Queried s p → s.board (addPoint p v)=s.board p) := by
  let C := 0 :: (List.range (T+P)).map (fun i => linearForm a b (run s i).pos)
  have hne : C≠[] := by simp [C]
  let X := C.max hne+1
  have bound {j : Nat} (hj : j<T+P) : linearForm a b (run s j).pos<X := by
    have hmem : linearForm a b (run s j).pos∈C :=
      List.mem_cons_of_mem 0 (List.mem_map.2 ⟨j,List.mem_range.2 hj,rfl⟩)
    have hmax := List.le_max_of_mem hmem
    dsimp [X]
    omega
  refine ⟨X,?_⟩
  intro p hp
  have hsum : linearForm a b (addPoint p v) = linearForm a b p + linearForm a b v :=
    linearForm_add _ _ _ _
  have hfwd : ∀ j<T+P, (run s j).pos≠addPoint p v := by
    intro j hj he
    have hb := bound hj
    rw [he,hsum] at hb
    omega
  have hbase : ∀ j<T+P, (run s j).pos≠p := by
    intro j hj he
    have hb := bound hj
    rw [he] at hb
    omega
  constructor
  · constructor
    · rintro ⟨i,hi⟩
      have htime : T≤i := by
        by_cases he : i<T
        · exact (hbase i (by omega) hi).elim
        · omega
      refine ⟨i+P,?_⟩
      have ht := (h i htime).1
      rw [hi] at ht
      exact ht
    · rintro ⟨i,hi⟩
      have htime : T+P≤i := by
        by_cases he : i<T+P
        · exact (hfwd i he hi).elim
        · omega
      refine ⟨i-P,?_⟩
      have ht := (h (i-P) (by omega)).1
      rw [show i-P+P=i by omega,hi] at ht
      exact add_right_inj.mp ht.symm
  · intro hq
    obtain ⟨i,hi⟩ := first_query_exists hq
    have htime : T≤i := by
      by_cases he : i<T
      · exact (hbase i (by omega) hi.1).elim
      · omega
    have hj := hi.shift h htime hfwd
    exact hj.read_initial.symm.trans ((h.reads_periodic htime).trans hi.read_initial)

/-- A single transported pair suffices: unqueried sites with unrelated
initial colors do not obstruct the coupling at this pair. -/
theorem pair_synchronized {s : State} {T P : Nat} {v p : Point}
    (h : HighwayFrom s T P v)
    (hbase : (run s (T+P)).board (addPoint p v)=(run s T).board p) :
    ∀ n≥T, (run s (n+P)).board (addPoint p v)=(run s n).board p := by
  suffices ∀ k, (run s (T+k+P)).board (addPoint p v)=(run s (T+k)).board p by
    intro n hn
    simpa only [Nat.add_sub_of_le hn] using this (n-T)
  intro k
  induction k with
  | zero => simpa only [Nat.add_zero] using hbase
  | succ k ih =>
    rw [show T+(k+1)+P=T+k+P+1 by omega]
    change flip (run s (T+k+P)).board (run s (T+k+P)).pos (addPoint p v) =
      flip (run s (T+k)).board (run s (T+k)).pos p
    have hp := (h (T+k) (by omega)).1
    change (run s (T+k+P)).pos=addPoint (run s (T+k)).pos v at hp
    rw [hp]
    by_cases he : p=(run s (T+k)).pos
    · subst p
      rw [flip_same,flip_same,ih]
    · rw [flip_other _ ((not_congr add_right_inj).2 he),flip_other _ he,ih]

theorem quiet_cell {s : State} {p : Point} {n : Nat}
    (h : ∀ i<n, (run s i).pos≠p) : (run s n).board p=s.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change flip (run s n).board (run s n).pos p = _
    rw [flip_other _ (Ne.symm (h n (by omega)))]
    exact ih (fun j hj => h j (by omega))

/-- For arbitrary initial boards, both the initial and the stabilized
color patterns repeat forward on the set of cells the ant queries.
An arbitrary untouched background is allowed to remain aperiodic. -/
theorem periodic_color_on_trace {s : State} {T P : Nat} {v : Point} {a b : Int} {w : Board}
    (h : HighwayFrom s T P v) (hv : 0<linearForm a b v) (hw : Settles s w) :
    ∃ X : Int, ∀ p, X≤linearForm a b p →
      (Queried s p ↔ Queried s (addPoint p v)) ∧
      (Queried s p → s.board (addPoint p v)=s.board p ∧ w (addPoint p v)=w p) := by
  obtain ⟨X,hX⟩ := initial_background_on_trace h hv
  let C := 0 :: (List.range (T+P)).map (fun i => linearForm a b (run s i).pos)
  have hc : C≠[] := by simp [C]
  refine ⟨max X (C.max hc+1),?_⟩
  intro p hp
  have ha : X≤linearForm a b p :=
    Int.le_trans (Int.le_max_left _ _) hp
  have hb : C.max hc+1≤linearForm a b p :=
    Int.le_trans (Int.le_max_right _ _) hp
  obtain ⟨he,hbck⟩ := hX p ha
  refine ⟨he,fun hq => ⟨hbck hq,?_⟩⟩
  have avoid (j : Nat) (hj : j<T+P) :
      (run s j).pos≠p ∧ (run s j).pos≠addPoint p v := by
    have hmem : linearForm a b (run s j).pos∈C :=
      List.mem_cons_of_mem 0 (List.mem_map.2 ⟨j,List.mem_range.2 hj,rfl⟩)
    have hm := List.le_max_of_mem hmem
    change linearForm a b (run s j).pos ≤ C.max hc at hm
    have hsum : linearForm a b (addPoint p v)=linearForm a b p+linearForm a b v :=
      linearForm_add _ _ _ _
    constructor
    · intro hh
      rw [hh] at hm
      omega
    · intro hh
      rw [hh,hsum] at hm
      omega
  have h0 : (run s (T+P)).board (addPoint p v)=(run s T).board p := by
    rw [quiet_cell (fun j hj => (avoid j hj).2),
      quiet_cell (fun j hj => (avoid j (by omega)).1),hbck hq]
  obtain ⟨t,ht⟩ := hw p
  obtain ⟨u,hu⟩ := hw (addPoint p v)
  have hs := pair_synchronized h h0 (T+t+u) (by omega)
  rw [ht _ (by omega),hu _ (by omega)] at hs
  exact hs

#print axioms FirstQuery.read_initial
#print axioms FirstQuery.shift
#print axioms initial_background_on_trace
#print axioms periodic_color_on_trace

end LangtonsAnt.Wake
