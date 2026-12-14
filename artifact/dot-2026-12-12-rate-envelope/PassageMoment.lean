import PassageTwins

/-!
# A quadratic occupation bound for depth-two cuts

The normalized key [0,2z] is unique among all depth-two cuts at the
same observation. Integrating the resulting pointwise sublevel bounds
saves a factor two compared with simply discarding all expensive cuts.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

private def layers (s : State) (i d : Nat) (xs : List Int) : Nat :=
  (xs.map (fun X => min (4*d) (fee s X [[0]] i))).sum

private def small (s : State) (i d : Nat) (xs : List Int) : List Int :=
  xs.filter (fun X => decide (fee s X [[0]] i < 4*(d+1)))

private theorem layer_step (s : State) (i d : Nat) (xs : List Int) :
    layers s i d xs+4*xs.length ≤ layers s i (d+1) xs+4*(small s i d xs).length := by
  induction xs with
  | nil => simp [layers,small]
  | cons X xs ih =>
    unfold layers small at *
    by_cases h : fee s X [[0]] i < 4*(d+1)
    · simp only [List.length_cons,List.filter_cons,decide_eq_true_eq,h,ite_true,
        List.map_cons,List.sum_cons]
      omega
    · simp only [List.length_cons,List.filter_cons,decide_eq_true_eq,h,ite_false,
        List.map_cons,List.sum_cons]
      omega

private theorem layer_le (s : State) (i d : Nat) (xs : List Int) :
    layers s i d xs ≤ totalFee s [[0]] i xs := by
  induction xs with
  | nil => simp [layers,totalFee]
  | cons X xs ih =>
    simp only [layers,totalFee,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem small_bound {s : State} {A : Int} {N i : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i ≤ N) (d : Nat)
    {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X ∈ xs, A ≤ X ∧ (stack X s i).length=2) :
    (small s i d xs).length ≤ 2*d+1 := by
  let F := (letters d).map (fun z => [0,2*z])
  have he : F.length=2*d+1 := by simp [F,letters]
  rw [← he]
  refine slot_bound h₀ hw hd hi ?_ (List.filter_sublist.nodup hn) ?_
  · intro w h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp
  intro X h
  obtain ⟨hX,hf⟩ := List.mem_filter.mp h
  have hfee : fee s X [[0]] i<4*(d+1) := of_decide_eq_true hf
  obtain ⟨ha,hs⟩ := hx X hX
  refine ⟨ha,?_⟩
  obtain ⟨a,b,hb⟩ : ∃ a b, stack X s i=[a,b] := by
    cases he' : stack X s i with
    | nil => simp [he'] at hs
    | cons a l =>
      rw [he',List.length_cons] at hs
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
      exact ⟨a,b,rfl⟩
  obtain ⟨_,z,hz,hlo,hhi⟩ := twin_delay hb
  apply List.mem_map.mpr
  refine ⟨z,List.mem_map.mpr ⟨(z+d).toNat,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  simp [shape,hb,normalized,hz]

/-- Any d supplies a linear lower bound on the time paid for depth-two
cuts. The subtractive constant corresponds to the centered interval of
cheapest keys; its center still costs at least four ticks. -/
theorem twin_linear {s : State} {A : Int} {N i : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i ≤ N) (d : Nat)
    {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X ∈ xs, A ≤ X ∧ (stack X s i).length=2) :
    4*(d+1)*xs.length+4 ≤ i+4*(d+1)*(d+1) := by
  have hh : 4*(d+1)*xs.length+4 ≤ layers s i (d+1) xs+4*(d+1)*(d+1) := by
    induction d with
    | zero =>
      have hc : 4*xs.length ≤ layers s i 1 xs := by
        clear hn
        induction xs with
        | nil => simp [layers]
        | cons X xs ih =>
          have ht := ih (fun Y hY => hx Y (List.mem_cons_of_mem X hY))
          have hs := (hx X (by simp)).2
          have hf : 4 ≤ fee s X [[0]] i := by
            cases he : stack X s i with
            | nil => simp [he] at hs
            | cons a l =>
              rw [he,List.length_cons] at hs
              obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
              exact (twin_delay he).1
          simp only [layers,List.map_cons,List.sum_cons,List.length_cons] at ht ⊢
          omega
      rw [Nat.zero_add]; omega
    | succ d ih =>
      have h1 := layer_step s i (d+1) xs
      have h2 := small_bound h₀ hw hd hi (d+1) hn hx
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at ih ⊢
      omega
  have hfee := totalFee_bound h₀ hw hd hi (F := [[0]]) (by simp) hn
    (fun X hX => (hx X hX).1)
  have hl := Nat.le_trans (layer_le s i (d+1) xs) hfee
  simp only [List.length_cons,List.length_nil] at hl
  omega

/-- In particular, r distinct depth-two cuts require at least r²+3
ticks (and at least r²+4 when r is positive and even). -/
theorem twin_quadratic {s : State} {A : Int} {N i : Nat}
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hd : DistinctThrough s A N) (hi : i ≤ N)
    {xs : List Int} (hn : xs.Nodup) (hp : 0<xs.length)
    (hx : ∀ X ∈ xs, A ≤ X ∧ (stack X s i).length=2) :
    xs.length*xs.length+4 ≤ i+xs.length%2 := by
  let d := (xs.length-1)/2
  have h := twin_linear h₀ hw hd hi d hn hx
  by_cases he : xs.length%2=0
  · have hm : xs.length=2*(d+1) := by dsimp [d];omega
    rw [he,hm]
    rw [hm] at h
    simp only [Nat.mul_assoc,Nat.mul_left_comm (d+1) 2] at h ⊢
    omega
  · have hm : xs.length+1=2*(d+1) := by dsimp [d];omega
    have h1 := congrArg (fun t => t*t) hm
    have h2 := congrArg (fun t => 2*t*xs.length) hm
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
      Nat.mul_assoc,Nat.mul_left_comm _ 2] at h1 h2 h
    omega

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.twin_linear
#print axioms LangtonsAnt.FinitePassage.twin_quadratic
