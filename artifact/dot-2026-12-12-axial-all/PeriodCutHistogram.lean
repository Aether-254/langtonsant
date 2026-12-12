import Oblique102

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay

def cutOf (s : State) (e : Nat) (east : Bool) : Int :=
  if east then (run s (e+1)).pos.1 else (run s e).pos.1

def cutDir (east : Bool) : Direction := if east then .east else .west

def cutTimes (s : State) (N : Nat) (X : Int) (east : Bool) : List Nat :=
  (List.range N).filter (fun i => decide ((run s (i+1)).dir=cutDir east ∧ cutOf s i east=X))

def cutPhases (s : State) (P : Nat) (c : Int) (east : Bool) : List Nat :=
  (List.range P).filter (fun i => decide ((run s (i+1)).dir=cutDir east ∧ cutOf s i east%3=c%3))

private theorem mem_times {s : State} {N i : Nat} {X : Int} {d : Bool} :
    i∈cutTimes s N X d ↔ i<N ∧ (run s (i+1)).dir=cutDir d ∧ cutOf s i d=X := by
  simp only [cutTimes,List.mem_filter,List.mem_range,decide_eq_true_eq]

private theorem mem_phases {s : State} {P i : Nat} {c : Int} {d : Bool} :
    i∈cutPhases s P c d ↔ i<P ∧ (run s (i+1)).dir=cutDir d ∧ cutOf s i d%3=c%3 := by
  simp only [cutPhases,List.mem_filter,List.mem_range,decide_eq_true_eq]

private theorem cutOf_shift {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (3,y)) (i k : Nat) (d : Bool) :
    cutOf s (P*k+i) d = cutOf s i d + 3*(k:Int) := by
  have hx (j : Nat) (_ : 0≤j) :
      (run s (j+P)).pos.1=(run s j).pos.1+3 :=
    congrArg Prod.fst (h j (Nat.zero_le _)).1
  have hz (i : Nat) : (run s (P*k+i)).pos.1=(run s i).pos.1+3*(k:Int) := by
    simpa only [Nat.zero_add, Int.mul_comm] using x_period_blocks hx k i
  cases d
  · exact hz i
  · unfold cutOf
    simp only [↓reduceIte]
    rw [show P*k+i+1=P*k+(i+1) by omega,hz]

private theorem dir_shift {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (3,y)) (i k : Nat) :
    (run s (P*k+i+1)).dir=(run s (i+1)).dir := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show P*(k+1)+i+1=P*k+i+1+P by rw [Nat.mul_succ]; omega,
      (h _ (Nat.zero_le _)).2,ih]

private theorem nat_size_of_fin_list (xs : List Nat) (f : Nat → Nat) :
    ∃ N : Nat, ∀ i∈xs, f i<N := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨max (f x+1) N,fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · have := Nat.le_max_left (f i+1) N
      omega
    · have := hN i hi
      have := Nat.le_max_right (f x+1) N
      omega

/-- Period phases and crossings of any sufficiently far representative
cut are in bijection, after a finite observation horizon. -/
theorem cut_histogram {s : State} {P : Nat} {y X : Int} {d : Bool}
    (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hX : ∀ i<P, cutOf s i d≤X) :
    ∃ M : Nat, ∀ N≥M, (cutTimes s N X d).length=(cutPhases s P X d).length := by
  let f := fun i : Nat => P*((X-cutOf s i d)/3).toNat+i
  obtain ⟨M,hM⟩ := nat_size_of_fin_list (cutPhases s P X d) f
  refine ⟨M,fun N hN => Nat.le_antisymm ?_ ?_⟩
  · let l := (cutTimes s N X d).map (fun i => i%P)
    have hdecomp (i : Nat) : P*(i/P)+i%P=i := Nat.div_add_mod i P
    have hval (i : Nat) :
        cutOf s i d=cutOf s (i%P) d+3*((i/P:Nat):Int) := by
      simpa only [hdecomp,Int.mul_comm] using cutOf_shift h (i%P) (i/P) d
    have hnd : l.Nodup := by
      unfold l List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem (l:=cutTimes s N X d) ?_
        (List.filter_sublist.nodup List.nodup_range)
      intro i j hi hj hne he
      have hi' := (mem_times.1 hi).2.2
      have hj' := (mem_times.1 hj).2.2
      have hvi := hval i
      have hvj := hval j
      rw [he,hi'] at hvi
      rw [hj'] at hvj
      have hdiv : i/P=j/P := by omega
      exact hne (by have := hdecomp i; have := hdecomp j; rw [hdiv,he] at *; omega)
    have hsub : l⊆cutPhases s P X d := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hi
      obtain ⟨_,hdir,hcut⟩ := mem_times.1 hj
      have hd := dir_shift h (j%P) (j/P)
      rw [hdecomp,hdir] at hd
      have hval' := hval j
      rw [hcut] at hval'
      have hmod : cutOf s (j%P) d%3=X%3 := by omega
      exact mem_phases.2 ⟨Nat.mod_lt _ hp,hd.symm,hmod⟩
    simpa only [l,List.length_map] using hnd.length_le_of_subset hsub
  · let l := (cutPhases s P X d).map f
    have hfmod (i : Nat) (hi : i<P) : f i%P=i := by
      dsimp [f]
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi]
    have hnd : l.Nodup := by
      unfold l List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem (l:=cutPhases s P X d) ?_
        (List.filter_sublist.nodup List.nodup_range)
      intro i j hi hj hne he
      have e := congrArg (fun v=>v%P) he
      simp only [hfmod _ (mem_phases.1 hi).1,hfmod _ (mem_phases.1 hj).1] at e
      exact hne e
    have hsub : l⊆cutTimes s N X d := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hi
      obtain ⟨hjp,hdir,hmod⟩ := mem_phases.1 hj
      have hef : f j<N := by have := hM j hj; omega
      let k := ((X-cutOf s j d)/3).toNat
      have hdiff : 0≤X-cutOf s j d := by have := hX j hjp; omega
      have hk : (k:Int)=(X-cutOf s j d)/3 := by
        dsimp [k]
        exact Int.toNat_of_nonneg (Int.ediv_nonneg hdiff (by decide))
      have he := cutOf_shift h j k d
      rw [hk] at he
      refine mem_times.2 ⟨hef,?_,?_⟩
      · change (run s (P*k+j+1)).dir=cutDir d
        rwa [dir_shift h]
      · change cutOf s (P*k+j) d=X
        omega
    simpa only [l,List.length_map] using hnd.length_le_of_subset hsub

private theorem cut_bool_pos (s : State) (e : Nat) (X : Int) :
    ((run s (e+1)).dir=cutDir true ∧ cutOf s e true=X) ↔
      (run s e).pos.1<X ∧ X≤(run s (e+1)).pos.1 := by
  have hm : (run s (e+1)).pos=move (run s e).pos (run s (e+1)).dir := rfl
  have hmx := congrArg Prod.fst hm
  cases hd : (run s (e+1)).dir <;>
    simp only [hd,move] at hmx <;>
    simp [-run_succ,cutDir,cutOf,hmx] <;> omega

private theorem cut_bool_neg (s : State) (e : Nat) (X : Int) :
    ((run s (e+1)).dir=cutDir false ∧ cutOf s e false=X) ↔
      X≤(run s e).pos.1 ∧ (run s (e+1)).pos.1<X := by
  have hm : (run s (e+1)).pos=move (run s e).pos (run s (e+1)).dir := rfl
  have hmx := congrArg Prod.fst hm
  cases hd : (run s (e+1)).dir <;>
    simp only [hd,move] at hmx <;>
    simp [-run_succ,cutDir,cutOf,hmx] <;> omega

private theorem east_is_times (s : State) (N : Nat) (X : Int) :
    eastEntries X s N = cutTimes s N X true := by
  unfold eastEntries cutTimes
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (cut_bool_pos s i X).symm

private def side (s : State) (X : Int) : Nat := if X≤s.pos.1 then 1 else 0

private theorem step_count_one (s : State) (N : Nat) (X : Int) (b : Bool) :
    (cutTimes s (N+1) X b).length=(cutTimes s N X b).length+
      (if (run s (N+1)).dir=cutDir b ∧ cutOf s N b=X then 1 else 0) := by
  unfold cutTimes
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases h : (run s (N+1)).dir=cutDir b ∧ cutOf s N b=X <;>
    simp [-run_succ,h]

private theorem step_cut_count (s : State) (N : Nat) (X : Int) :
    (cutTimes s N X true).length+side s X =
      (cutTimes s N X false).length+side (run s N) X := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [step_count_one,step_count_one]
    have h1 : (run s N).pos.1<X ↔ ¬ X≤(run s N).pos.1 := by omega
    have h2 : (run s (N+1)).pos.1<X ↔ ¬ X≤(run s (N+1)).pos.1 := by omega
    unfold side at *
    by_cases h₁ : X≤(run s N).pos.1 <;> by_cases h₂ : X≤(run s (N+1)).pos.1 <;>
      simp [-run_succ,cut_bool_pos,cut_bool_neg,h1,h2,h₁,h₂] at ih ⊢ <;>
      omega

theorem exact_phase_cut_histogram {s : State} {y : Int}
    (h : HighwayFrom s 0 102 (3,y)) (hf : FiniteSupport s.board) (c : Int) :
    (cutPhases s 102 c true).length=9 ∧ (cutPhases s 102 c false).length=8 := by
  obtain ⟨A,hA⟩ := three_columns_exact_nine Eight.ninth_transfer h hf
  let L := max A (s.pos.1+105)
  let X := L + (c-L)%3
  have hLX : L≤X := by dsimp [X]; omega
  have hres : X%3=c%3 := by dsimp [X]; omega
  have hX (i : Nat) (hi : i<102) (d : Bool) : cutOf s i d≤X := by
    have h₁ := x_le_xstart_add_time s i
    have h₂ := x_le_xstart_add_time s (i+1)
    cases d
    · change (run s i).pos.1≤X
      dsimp [L] at hLX
      omega
    · change (run s (i+1)).pos.1≤X
      dsimp [L] at hLX
      omega
  obtain ⟨M₁,hM₁⟩ := cut_histogram (d:=true) h (by decide) (fun i hi => hX i hi true)
  obtain ⟨M₂,hM₂⟩ := cut_histogram (d:=false) h (by decide) (fun i hi => hX i hi false)
  have hp (n : Nat) (_ : 0≤n) : (run s (n+102)).pos.1=(run s n).pos.1+3 :=
    congrArg Prod.fst (h n (Nat.zero_le _)).1
  let k := M₁+M₂+(X+13-s.pos.1).toNat+1
  let N := 102*k
  have hN : X+13≤(run s N).pos.1 := by
    have ht := x_period_blocks hp k 0
    simp only [Nat.zero_add,Nat.add_zero,run_zero] at ht
    dsimp [N,k] at *
    omega
  have h9 := (hA X (by dsimp [L] at hLX; omega)).2 N hN
  rw [east_is_times] at h9
  have hflux := step_cut_count s N X
  have h₁ : ¬X≤s.pos.1 := by dsimp [L] at hLX; omega
  have h₂ : X≤(run s N).pos.1 := by omega
  simp [side,h₁,h₂] at hflux
  have h₉ := hM₁ N (by dsimp [N,k]; omega)
  have h₈ := hM₂ N (by dsimp [N,k]; omega)
  have he (b : Bool) : cutPhases s 102 X b=cutPhases s 102 c b := by
    simp only [cutPhases,hres]
  rw [he] at h₉ h₈
  omega

#print axioms cut_histogram
#print axioms exact_phase_cut_histogram

end LangtonsAnt.FreshPieces
