import GapRims

/-! For a translated diagonal tail the eighteen-column lower coverage
and eighteen-column upper coverage transfer to a single period. -/
namespace LangtonsAnt.Oblique.Gap
open DiagonalStrip

variable {s : State} {B m : Int} {P S T : Nat}

theorem sample (hh : HighwayFrom s T P (m,-m)) (hp : 0 < P)
    (N : Nat) (ht : T ≤ N) (i : Nat) :
    ∃ j < P, (run s (N+j)).pos.1 % m = (run s (N+i)).pos.1 % m ∧
      weight (run s (N+j)).pos = weight (run s (N+i)).pos := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < P
    · exact ⟨i,hi,rfl,rfl⟩
    obtain ⟨j,hj,hx,hy⟩ := ih (i-P) (by omega)
    have he := (hh (N+(i-P)) (by omega)).1
    rw [show N+(i-P)+P=N+i by omega] at he
    refine ⟨j,hj,?_,?_⟩
    · rw [he,hx]
      simp
    · rw [he,hy]
      simp [weight]
      omega

theorem residues (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) (c : Int) :
    (∃ i < P, ∃ a : Nat, a < 18 ∧ (run s (S+T+i)).pos.1%m = (c+a)%m ∧
      weight (run s (S+T+i)).pos = B) ∧
    (∃ i < P, ∃ a : Nat, a < 18 ∧ (run s (S+T+i)).pos.1%m = (c+6+a)%m ∧
      weight (run s (S+T+i)).pos = B+14) := by
  let U := S+T
  obtain ⟨A,hA⟩ := far_rims (S := U) hf (B := B) (fun t ht => hs t (by unfold U at ht; omega)) hn
  let X := A+(c+6-A)%m
  have hx : A ≤ X := by
    unfold X
    have := Int.emod_nonneg (c+6-A) (by omega : m ≠ 0)
    omega
  have he : X%m = (c+6)%m := by
    unfold X
    rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show A+(c+6-A)=c+6 by omega]
  let k := (X+17-(run s U).pos.1).toNat
  have heast : X+17 ≤ (run s (U+P*k)).pos.1 := by
    have hg := x_period_blocks (s:=s) (T:=U) (P:=P) (m:=m)
      (fun t ht => congrArg Prod.fst (hh t (by unfold U at ht; omega)).1) k 0
    simp only [Nat.add_zero] at hg
    have hl := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ m) (by omega : 0 ≤ (k:Int))
    rw [Int.mul_one] at hl
    unfold k at *
    omega
  obtain ⟨⟨i,hi,_,hix,hiy,hiz⟩,⟨j,hj,_,hjx,hjy,hjz⟩⟩ := hA X hx (P*k) heast
  have lift (t : Nat) (ht : U ≤ t) (a : Int) (hlo : X+a ≤ (run s t).pos.1)
      (n : Nat) (hhi : (run s t).pos.1 < X+a+n) :
      ∃ i < P, ∃ d : Nat, d < n ∧ (run s (U+i)).pos.1%m = (c+6+a+d)%m ∧
        weight (run s (U+i)).pos = weight (run s t).pos := by
    obtain ⟨u,hu,hval,hwt⟩ := sample hh hp U (by unfold U; omega) (t-U)
    rw [show U+(t-U)=t by omega] at hval hwt
    let d := ((run s t).pos.1-(X+a)).toNat
    refine ⟨u,hu,d,by unfold d; omega,?_,hwt⟩
    rw [hval,show (run s t).pos.1=X+(a+d) by unfold d; omega,
      Int.add_emod X (a+d),he,←Int.add_emod,←Int.add_assoc]
  constructor
  · have hv := lift i hi (-6) (by omega) 18 (by omega)
    rw [show c+6+ -6=c by omega,hiz] at hv
    exact hv
  · have hv := lift j hj 0 (by omega) 18 (by omega)
    rw [Int.add_zero,hjz] at hv
    exact hv

theorem cover {n : Nat} (hm : 0 < m) (x : Nat → Int) (f : Nat → Bool)
    (h : ∀ c : Int, ∃ i < P, ∃ d : Nat, d < n ∧ x i % m = (c+d)%m ∧ f i = true) :
    m.toNat ≤ n*((List.range P).filter f).length := by
  let pts := fun i : Nat => (List.range n).map (fun d : Nat => ((x i-d)%m).toNat)
  have hcov : List.range m.toNat ⊆ ((List.range P).filter f).flatMap pts := by
    intro c hc
    have hlt := List.mem_range.mp hc
    obtain ⟨i,hi,d,hd,hx,hf⟩ := h c
    refine List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,hf⟩,
      List.mem_map.mpr ⟨d,List.mem_range.mpr hd,?_⟩⟩
    rw [Int.sub_emod,hx,←Int.sub_emod,Int.add_sub_cancel,
      Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  have hlen (l : List Nat) : (l.flatMap pts).length = n*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      simp [pts,Nat.add_comm]
  have := List.nodup_range.length_le_of_subset hcov
  rwa [List.length_range,hlen] at this

theorem periodic_counts (hf : FiniteSupport s.board) (hm : 0 < m) (hp : 0 < P)
    (hh : HighwayFrom s T P (m,-m))
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    m.toNat ≤ 18*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B))).length ∧
    m.toNat ≤ 18*((List.range P).filter
      (fun i => decide (weight (run s (S+T+i)).pos=B+14))).length := by
  constructor
  · apply cover hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,d,hd,hx,hy⟩ := (residues hf hm hp hh hs hn c).1
    exact ⟨i,hi,d,hd,hx,decide_eq_true hy⟩
  · apply cover hm (fun i => (run s (S+T+i)).pos.1)
    intro c
    obtain ⟨i,hi,d,hd,hx,hy⟩ := (residues hf hm hp hh hs hn (c-6)).2
    rw [Int.sub_add_cancel] at hx
    exact ⟨i,hi,d,hd,hx,decide_eq_true hy⟩

end LangtonsAnt.Oblique.Gap
