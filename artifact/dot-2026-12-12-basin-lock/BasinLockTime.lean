import BasinLockPrice

/-!
# A prefix shortfall forces future visits in the same fence

Pay only distinct times. Every observed low in a fresh slab is
unique, without an assumed bound on later visits to higher ranks.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

noncomputable def events (F : Nat → Prop) (n : Nat) : List Nat := by
  classical
  exact (List.range n).filter fun i => decide (F i)

theorem mem {F : Nat → Prop} {n i : Nat} : i∈events F n ↔ i<n ∧ F i := by
  classical
  simp [events]

theorem split (l : List Nat) (n : Nat) :
    (l.filter (·<n)).length + (l.filter (n≤·)).length=l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a<n
    · simp [h,show ¬n≤a by omega];omega
    simp [h,show n≤a by omega];omega

theorem due {F : Nat → Prop} {k : Nat} (u : Credit k F) (n : Nat) :
    Credit (k-(events F n).length) (fun i => n≤i ∧ F i) := by
  obtain ⟨l,nd,h,e⟩ := u
  have sub : l.filter (·<n) ⊆ events F n := by
    intro i hi
    obtain ⟨g,v⟩ := List.mem_filter.mp hi
    exact mem.mpr ⟨of_decide_eq_true v,e _ g⟩
  have hc := (nd.sublist (List.filter_sublist (p:=fun i => decide (i<n)))).length_le_of_subset sub
  have t := split l n
  apply Cove.cut (n:=(l.filter (n≤·)).length) _ (by omega)
  refine ⟨_,nd.sublist List.filter_sublist,rfl,?_⟩
  intro i hi
  obtain ⟨g,v⟩ := List.mem_filter.mp hi
  exact ⟨of_decide_eq_true v,e _ g⟩

def wall (s : State) (q : Bool) (A B r : Int) (i : Nat) :=
  A≤(run s i).pos.1 ∧ (run s i).pos.1<B ∧ rank s q i=r

theorem once (a : Rim s q A B r) {x : Int} (l : A≤x) (u : x<B) :
    Cape.Once s q x (r-x) := by
  apply Cape.low_once _ (a.empty x (by omega) (by omega))
  · rw [show r-x=r-(x-1)-1 by omega]
    exact a.empty _ (by omega) (by omega)
  intro e
  have h := a.start
  rw [e] at h
  dsimp only at h
  omega

theorem observed (a : Rim s q A B r) (n : Nat) :
    Listed s q A B r ((events (wall s q A B r) n).map fun i => (run s i).pos.1) := by
  constructor
  · unfold List.Nodup
    rw [List.pairwise_map]
    have h : (events (wall s q A B r) n).Nodup := List.nodup_range.sublist List.filter_sublist
    refine List.Pairwise.imp_of_mem ?_ h
    intro i j hi hj e z
    obtain ⟨_,l,u,r⟩ := mem.mp hi
    exact e (once a l u i j (Delta.touch r rfl) (Delta.touch (mem.mp hj).2.2.2 z.symm))
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,l,u,r⟩ := mem.mp hi
  exact ⟨l,u,i,Delta.touch r rfl⟩

end LangtonsAnt.Basin.Lock
