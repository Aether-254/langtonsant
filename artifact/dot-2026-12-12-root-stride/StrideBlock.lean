import StrideRoot

/-!
# The four sampling residues

Every block of four queries begins with a complete set of the four
coordinate-parity classes. The starting phase of each class remains
fixed modulo four. We count the positions queried, not the additional
terminal position after a block.
-/

namespace LangtonsAnt.RangePower.Root.Stride
open Phase
open Duo.HueClock (freq_one freq_add cycle)

variable {s : State} {A : List Point} {m n : Nat}

theorem hits (C : Hue) (s : State) : ∃ r<4, hue (run s r).pos=C := by
  have he : 0<freq C s 4 := by rw [complete_block];decide
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp he
  obtain ⟨hi,hh⟩ := List.mem_filter.mp hr
  exact ⟨r,List.mem_range.mp hi,@of_decide_eq_true _ (Classical.propDecidable _) hh⟩

theorem residue (s : State) (k : Nat) :
    hue (run s (4*k)).pos=hue s.pos := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,run_add,cycle,ih]

theorem sample_phase (s : State) (r k : Nat) :
    hue (run s (r+4*k)).pos=hue (run s r).pos := by
  rw [run_add,residue]

theorem phase_cost (hc : scan 56 [] Profile.white=true) (C : Hue)
    (hm : 0<m) (hu : m≤3) (h : ∀ i<20*m, (run s i).pos∈A) :
    m+1≤(part C A).length := by
  obtain ⟨r,hr,he⟩ := hits C s
  have ht : Covers (part C A) (run s r) (5*m) := by
    intro i hi
    rw [←run_add]
    exact List.mem_filter.mpr ⟨h _ (by omega),decide_eq_true ((sample_phase s r i).trans he)⟩
  apply Nat.lt_of_not_ge
  intro hl
  exact (Nat.lt_irrefl _ (limit hc hm hu hl ht)).elim

theorem block_cost (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (h : ∀ i<20*m, (run s i).pos∈A) :
    4*(m+1)≤A.length := by
  have h₀ := phase_cost hc (false,false) hm hu h
  have h₁ := phase_cost hc (false,true) hm hu h
  have h₂ := phase_cost hc (true,false) hm hu h
  have h₃ := phase_cost hc (true,true) hm hu h
  rw [←part_lengths,total]
  omega

theorem patch_charge (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (A : List Point) (s : State) :
    4*(m+1)≤A.length+outside A s (20*m) := by
  let L := Mouth.times (fun p => p∉A) s (20*m)
  let B := A ++ L.map (fun i => (run s i).pos)
  have ht (i : Nat) (hi : i<20*m) : (run s i).pos∈B := by
    apply List.mem_append.mpr
    by_cases he : (run s i).pos∈A
    · exact Or.inl he
    exact Or.inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨List.mem_range.mpr hi,@decide_eq_true _ (Classical.propDecidable _) he⟩,rfl⟩)
  have he := block_cost hc hm hu ht
  rw [show B=A ++ L.map (fun i => (run s i).pos) by rfl,List.length_append,
    List.length_map] at he
  exact he

theorem pressure (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (A : List Point) (s : State) (n : Nat) :
    (4*(m+1)-A.length)*(n/(20*m))≤outside A s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : 20*m≤n
    · have ht := ih (n-20*m) (by omega) (run s (20*m))
      have he := patch_charge hc hm hu A s
      have hw : outside A s n=outside A s (20*m)+outside A (run s (20*m)) (n-20*m) := by
        conv => lhs;rw [←Nat.add_sub_of_le hn]
        exact Picket.Mesh.tally_add _ _ _ _
      rw [Nat.div_eq_sub_div (by omega : 0<20*m) hn,Nat.mul_add,Nat.mul_one]
      omega
    · rw [Nat.div_eq_of_lt (by omega : n<20*m),Nat.mul_zero]
      exact Nat.zero_le _

end LangtonsAnt.RangePower.Root.Stride
