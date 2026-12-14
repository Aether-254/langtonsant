import FoldExact

namespace LangtonsAnt.FreshPieces.Fold

def Covers (xs : List Point) (b : Board) : Prop :=
  ∀ p, b p=true → p∈xs

def queries (s : State) (N : Nat) : List Point :=
  (List.range N).map fun i => (run s i).pos

theorem query_cover_run {s : State} {xs : List Point}
    (h : Covers xs s.board) (n : Nat) :
    Covers (xs++queries s n) (run s n).board := by
  induction n with
  | zero => simpa [queries] using h
  | succ n ih =>
    intro p hp
    by_cases he : p=(run s n).pos
    · simpa only [queries,List.range_succ,List.map_append,List.map_singleton,
        List.mem_append,List.mem_singleton] using
        (Or.inr (Or.inr he) :
          p∈xs ∨ p∈queries s n ∨ p=(run s n).pos)
    · have hh : (run s n).board p=true := by
        simpa only [run_succ,step,flip_other _ he] using hp
      have hmem := ih p hh
      rw [queries,List.range_succ,List.map_append,List.map_singleton,
        ←List.append_assoc]
      exact List.mem_append_left _ hmem

def planned (P : Nat) : State → List Int → List Point
  | _,[] => []
  | s,y::ys => queries s P ++ planned P (launch (returned P s).board y) ys

theorem planned_length (P : Nat) (s : State) (ys : List Int) :
    (planned P s ys).length=P*ys.length := by
  induction ys generalizing s with
  | nil => simp [planned]
  | cons y ys ih =>
    simp [planned,queries,ih,Nat.mul_succ,Nat.add_comm]

theorem planned_covers (P : Nat) (s : State) (ys : List Int)
    {xs : List Point} (h : Covers xs s.board) :
    Covers (xs++planned P s ys) (rebuild P s ys).board := by
  induction ys generalizing s xs with
  | nil => simpa [planned,rebuild] using h
  | cons y ys ih =>
    have hu : Covers (xs++queries s P) (returned P s).board := by
      obtain ⟨t,ht,he,_⟩ := returned_run P s
      rw [he]
      intro p hp
      have hh := query_cover_run h t p hp
      rcases List.mem_append.mp hh with h₁|h₂
      · exact List.mem_append_left _ h₁
      · obtain ⟨i,hi,hp'⟩ := List.mem_map.mp h₂
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨i,List.mem_range.mpr (by have := List.mem_range.mp hi;omega),hp'⟩)
    simpa only [planned,rebuild,List.append_assoc] using
      (ih (s:=launch (returned P s).board y) hu)

theorem seed_cover (P : Nat) (ys : List Int) :
    ∃ xs : List Point, xs.length=P*ys.length ∧ Covers xs (seed P ys).board := by
  let s := launch (fun _ => false) 0
  have h : Covers [] s.board := by
    intro p hp
    exact (Bool.false_ne_true hp).elim
  exact ⟨planned P s ys,planned_length P s ys,by
    change Covers (planned P s ys) (rebuild P s ys).board
    simpa only [List.nil_append] using planned_covers P s ys h⟩

theorem possible_seed_cover {v : Point} {P : Nat} (h : possible v P=true) :
    ∃ (s : State) (xs : List Point), xs.length≤P*bound v P ∧
      Covers xs s.board ∧ EasternTile s 0 P v ∧ HighwayFrom s 0 P v := by
  obtain ⟨ys,ha,ht⟩ := possible_iff.mp h
  obtain ⟨xs,hn,hc⟩ := seed_cover P ys
  refine ⟨seed P ys,xs,?_,hc,test_tile ht,test_highway ht⟩
  rw [hn]
  exact Nat.mul_le_mul_left P (admissible_iff.mp ha).1

#print axioms query_cover_run
#print axioms planned_length
#print axioms planned_covers
#print axioms seed_cover
#print axioms possible_seed_cover
end LangtonsAnt.FreshPieces.Fold
