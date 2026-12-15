import BasinWingCounts

/-!
# Cyclic shadows of distinguished residue classes

A shadow is the set of *distinct starts* of intervals covering at
least one marked class. Its cardinality is bounded by the cycle size,
by disjoint interval counting, and also by the number of run starts.
-/
namespace LangtonsAnt.Basin.Screen
open Wing

def spray (m : Int) (xs : List Int) (offset w : Nat) :=
  xs.flatMap fun x => (List.range w).map fun j : Nat => (x-(j+offset:Nat))%m

def shadow (m : Int) (xs : List Int) (w : Nat) := Wing.unique (spray m xs 0 w)

def fronts (m : Int) (xs : List Int) :=
  xs.filter fun x => decide ((x-1)%m∉xs)

def Normal (m : Int) (xs : List Int) := ∀ x∈xs, 0≤x ∧ x<m

variable {xs : List Int} {c x m : Int} {w j : Nat}

theorem spray_size (m : Int) (xs : List Int) (o w : Nat) :
    (spray m xs o w).length=w*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold spray at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem shadow_iff : c∈shadow m xs w ↔ ∃ x∈xs, ∃ j : Nat, j<w ∧ (x-(j:Int))%m=c := by
  simp only [shadow,Wing.unique_iff,spray,List.mem_flatMap,List.mem_map,List.mem_range,Nat.add_zero]

theorem shadow_normal (hm : 0<m) (xs : List Int) (w : Nat) : Normal m (shadow m xs w) := by
  intro c hc
  obtain ⟨_,_,_,_,rfl⟩ := shadow_iff.mp hc
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hm⟩

theorem cap (hm : 0<m) (xs : List Int) (w : Nat) : (shadow m xs w).length≤m.natAbs := by
  have sub : shadow m xs w ⊆ (List.range m.natAbs).map (fun z : Nat => (z:Int)) := by
    intro c hc
    obtain ⟨hl,hu⟩ := shadow_normal hm xs w c hc
    exact List.mem_map.mpr ⟨c.toNat,List.mem_range.mpr (by omega),by omega⟩
  simpa only [shadow,List.length_map,List.length_range] using
    (Wing.unique_nodup _).length_le_of_subset sub

theorem factor (m : Int) (xs : List Int) (w : Nat) :
    (shadow m xs w).length≤w*xs.length := by
  rw [←spray_size m xs 0 w]
  exact Wing.unique_le _

theorem detach (hn : Normal m xs) (hx : x∈xs) (j : Nat) :
    (x-(j:Int))%m∈xs ∨
      ∃ y∈fronts m xs, ∃ k : Nat, k<j ∧ (y-(k+1:Nat))%m=(x-(j:Int))%m := by
  induction j generalizing x with
  | zero =>
    obtain ⟨hl,hu⟩ := hn x hx
    simpa [Int.emod_eq_of_lt hl hu] using hx
  | succ j ih =>
    by_cases h : (x-1)%m∈xs
    · have h' := ih h
      rw [Int.emod_sub_emod,show x-1-(j:Int)=x-(j+1:Nat) by omega] at h'
      rcases h' with he|⟨y,hy,k,hk,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨y,hy,k,by omega,he⟩
    · exact Or.inr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true h⟩,j,by omega,rfl⟩

theorem cluster (hn : Normal m xs) (w : Nat) :
    (shadow m xs w).length≤xs.length+(w-1)*(fronts m xs).length := by
  have sub : shadow m xs w ⊆ xs ++ spray m (fronts m xs) 1 (w-1) := by
    intro c hc
    obtain ⟨x,hx,j,hj,rfl⟩ := shadow_iff.mp hc
    apply List.mem_append.mpr
    rcases detach hn hx j with h|⟨y,hy,k,hk,he⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr
        ⟨k,List.mem_range.mpr (by omega),he⟩⟩)
  simpa only [shadow,List.length_append,spray_size] using
    (Wing.unique_nodup _).length_le_of_subset sub

end LangtonsAnt.Basin.Screen
