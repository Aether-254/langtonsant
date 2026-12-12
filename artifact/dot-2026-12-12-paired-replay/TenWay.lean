import TenClosure
import TenPair

namespace LangtonsAnt.WidthTen

private theorem west_stop {X B : Int} {f z : Nat} {s : State} {y : Int}
    (h : Physical (X+1) B f s (.west z y)) :
    ∃ j < f, (run s j).pos.1 < X+1 ∧ weight (run s j).pos-B = y ∧
      CellMask (X+1) B (run s j).board z ∧ ∀ i < j, X+1 ≤ (run s i).pos.1 := by
  induction f generalizing s with
  | zero => exact Outcome.noConfusion h
  | succ f ih =>
    by_cases hw : weight s.pos < B ∨ B+10 < weight s.pos
    · simp [Physical,hw] at h
    by_cases hx : s.pos.1 < X+1
    · rw [Physical,ite_eq_right hw,ite_eq_left hx] at h
      obtain ⟨m,hm,he⟩ := h
      cases he
      exact ⟨0,by omega,hx,rfl,hm,fun i hi => by omega⟩
    · rw [Physical,ite_eq_right hw,ite_eq_right hx] at h
      rcases h with ⟨_,he⟩ | ⟨_,hn⟩
      · exact Outcome.noConfusion he
      · obtain ⟨j,hj,hwest,hy,hz,hpre⟩ := ih hn
        have hr (i : Nat) : run (step s) i = run s (1+i) := by
          simpa only [show run s 1 = step s by rfl] using (run_add s 1 i).symm
        rw [hr] at hwest hy hz
        refine ⟨1+j,by omega,hwest,hy,hz,?_⟩
        intro i hi
        cases i with
        | zero => exact Int.le_of_not_gt hx
        | succ i =>
          rw [show i+1=1+i by omega,←hr]
          exact hpre _ (by omega)

private theorem no_wall {X B : Int} {s : State} {f : Nat}
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ¬ Physical X B f s .wall := by
  intro h
  induction f generalizing s with
  | zero => exact Outcome.noConfusion h
  | succ f ih =>
    have hh := hs 0
    have hw : ¬ (weight s.pos < B ∨ B+10 < weight s.pos) := by
      change B ≤ weight s.pos ∧ weight s.pos ≤ B+10 at hh
      omega
    by_cases hx : s.pos.1 < X
    · rw [Physical,ite_eq_right hw,ite_eq_left hx] at h
      obtain ⟨_,_,he⟩ := h
      exact Outcome.noConfusion he
    · rw [Physical,ite_eq_right hw,ite_eq_right hx] at h
      rcases h with ⟨_,he⟩ | ⟨_,hn⟩
      · exact Outcome.noConfusion he
      · apply ih (s := step s) ?_ hn
        intro j
        have hr : run (step s) j = run s (1+j) := by
          simpa only [show run s 1 = step s by rfl] using (run_add s 1 j).symm
        rw [hr]
        exact hs _

private theorem seed_stop {X B : Int} {s : State} {f : Nat}
    (h : Physical X B f s .seed) : ∃ j < f, AtSeed B (run s j) := by
  induction f generalizing s with
  | zero => exact Outcome.noConfusion h
  | succ f ih =>
    by_cases hw : weight s.pos < B ∨ B+10 < weight s.pos
    · simp [Physical,hw] at h
    by_cases hx : s.pos.1 < X
    · rw [Physical,ite_eq_right hw,ite_eq_left hx] at h
      obtain ⟨_,_,he⟩ := h
      exact Outcome.noConfusion he
    · rw [Physical,ite_eq_right hw,ite_eq_right hx] at h
      rcases h with ⟨ha,_⟩ | ⟨_,hn⟩
      · exact ⟨0,by omega,ha⟩
      · obtain ⟨j,hj,ha⟩ := ih hn
        have hr : run (step s) j = run s (1+j) := by
          simpa only [show run s 1 = step s by rfl] using (run_add s 1 j).symm
        exact ⟨1+j,by omega,hr ▸ ha⟩

private theorem keep_col {X B : Int} {s : State} {a j : Nat}
    (ha : ColMask X B s.board a) (hp : ∀ i < j, X+1 ≤ (run s i).pos.1) :
    ColMask X B (run s j).board a := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    intro p hpx hlo hhi
    have h := hp j (by omega)
    have hne : p ≠ (run s j).pos := fun heq => by rw [heq] at hpx; omega
    change flip (run s j).board (run s j).pos p = _
    rw [flip_other _ hne]
    exact ih (fun i hi => hp i (by omega)) p hpx hlo hhi

/-- A packed renewal entering from the immediately adjacent column returns
exactly to that starting column, heading west; the starting column was not
written during this renewal. -/
theorem go_west_witness {X B : Int} {s : State} {a z z' f : Nat} {y : Int}
    (hx : s.pos.1 = X+1) (ha : ColMask X B s.board a) (hz : CellMask (X+1) B s.board z)
    (h : go f z 0 (weight s.pos-B) s.dir = .west z' y) :
    ∃ j, j<f ∧ 0<j ∧ (run s j).pos.1=X ∧ (run s j).dir=.west ∧
      weight (run s j).pos-B = y ∧ ColMask X B (run s j).board a ∧
      CellMask (X+1) B (run s j).board z' := by
  have h' := (go_exact hz f (.west z' y)).1 (by simpa only [hx,Int.sub_self] using h)
  obtain ⟨j,hj,hxj,hy,hz',hp⟩ := west_stop h'
  have ha' := keep_col ha hp
  cases j with
  | zero => change s.pos.1 < X+1 at hxj; omega
  | succ n =>
    have hw := hp n (by omega)
    have he : (run s (n+1)).pos = move (run s n).pos (run s (n+1)).dir := rfl
    have hm : (run s (n+1)).pos.1 = X ∧ (run s (n+1)).dir = .west := by
      cases hd : (run s (n+1)).dir with
      | north =>
        rw [hd] at he
        have hpos := congrArg Prod.fst he
        change (run s (n+1)).pos.1 = (run s n).pos.1 at hpos
        omega
      | east =>
        rw [hd] at he
        have hpos := congrArg Prod.fst he
        change (run s (n+1)).pos.1 = (run s n).pos.1+1 at hpos
        omega
      | south =>
        rw [hd] at he
        have hpos := congrArg Prod.fst he
        change (run s (n+1)).pos.1 = (run s n).pos.1 at hpos
        omega
      | west =>
        rw [hd] at he
        have hpos := congrArg Prod.fst he
        change (run s (n+1)).pos.1 = (run s n).pos.1-1 at hpos
        exact ⟨by omega,rfl⟩
    exact ⟨n+1,hj,by omega,hm.1,hm.2,hy,ha',hz'⟩

theorem go_wall_impossible {X B : Int} {s : State} {z f : Nat}
    (hx : s.pos.1 = X) (hz : CellMask X B s.board z)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    go f z 0 (weight s.pos-B) s.dir ≠ .wall := by
  intro h
  exact no_wall hs ((go_exact hz f .wall).1 (by simpa only [hx,Int.sub_self] using h))

theorem go_seed_witness {X B : Int} {s : State} {z f : Nat}
    (hx : s.pos.1 = X) (hz : CellMask X B s.board z)
    (h : go f z 0 (weight s.pos-B) s.dir = .seed) :
    ∃ j < f, AtSeed B (run s j) :=
  seed_stop ((go_exact hz f .seed).1 (by simpa only [hx,Int.sub_self] using h))

#print axioms go_west_witness
#print axioms go_wall_impossible
#print axioms go_seed_witness

end LangtonsAnt.WidthTen
