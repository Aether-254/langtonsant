import CornerCone

/-!
# A triangular memory alphabet for any odd train
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

/-- At an eastern launch the fresh edge itself need not be stored.
The remaining triangular positions are indexed by (u,v), where
u = X−x is positive and v = y−Y is nonnegative. -/
def triangle : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (List.range (n+1)).map (fun i => (n+1-i,i)) ++ triangle n

def area (m : Nat) := m*(m+1)/2

theorem length_triangle (m : Nat) : (triangle m).length=area m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [triangle,List.length_append,List.length_map,List.length_range,ih]
    unfold area
    rw [Nat.succ_mul m (m+1+1),Nat.mul_add m (m+1),Nat.mul_one]
    omega

theorem inside {u v m : Nat} (hu : 0<u) (hp : u+v≤m) : (u,v)∈triangle m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [triangle,List.mem_append]
    by_cases he : u+v=m+1
    · exact .inl (List.mem_map.mpr ⟨v,List.mem_range.mpr (by omega),by simp;omega⟩)
    exact .inr (ih (by omega))

def pack {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | p::ps => 2*pack f ps+(if f p then 1 else 0)

theorem pack_lt {α : Type} (f : α → Bool) (ps : List α) : pack f ps<2^ps.length := by
  induction ps with
  | nil => simp [pack]
  | cons p ps ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem pack_unique {α : Type} {f g : α → Bool} {ps : List α} (he : pack f ps=pack g ps) :
    ∀ p∈ps, f p=g p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [pack,pack] at he
    have h : f p=g p ∧ pack f ps=pack g ps := by
      cases hf : f p <;> cases hg : g p <;> simp [hf,hg] at he ⊢ <;> omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h.1
    exact ih h.2 q hq

theorem repeat_index {N : Nat} {f : Nat → Nat} (h : ∀ i≤N, f i<N) :
    ∃ i j, i<j ∧ j≤N ∧ f i=f j := by
  apply Classical.byContradiction
  intro hn
  have hnodup : ((List.range (N+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj hij he
    exact hn ⟨i,j,hij,Nat.lt_succ_iff.mp (List.mem_range.mp hj),he⟩
  have hs : (List.range (N+1)).map f ⊆ List.range N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i (Nat.lt_succ_iff.mp (List.mem_range.mp hi)))
  have := hnodup.length_le_of_subset hs
  simp only [List.length_map,List.length_range] at this
  omega

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.length_triangle
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.inside
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.pack_unique
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.repeat_index
