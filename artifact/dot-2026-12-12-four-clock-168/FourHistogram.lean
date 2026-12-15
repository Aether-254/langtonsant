import PeriodCutHistogram

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay

def fourPhases (s : State) (P : Nat) (c : Int) (east : Bool) : List Nat :=
  (List.range P).filter (fun i => decide ((run s (i+1)).dir=cutDir east ∧ cutOf s i east%4=c%4))

private theorem mem_four_times {s : State} {N i : Nat} {X : Int} {d : Bool} :
    i∈cutTimes s N X d ↔ i<N ∧ (run s (i+1)).dir=cutDir d ∧ cutOf s i d=X := by
  simp only [cutTimes,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem mem_fourPhases {s : State} {P i : Nat} {c : Int} {d : Bool} :
    i∈fourPhases s P c d ↔ i<P ∧ (run s (i+1)).dir=cutDir d ∧ cutOf s i d%4=c%4 := by
  simp only [fourPhases,List.mem_filter,List.mem_range,decide_eq_true_eq]

private theorem cutOf_shift {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (4,y)) (i k : Nat) (d : Bool) :
    cutOf s (P*k+i) d = cutOf s i d + 4*(k:Int) := by
  have hx (j : Nat) (_ : 0≤j) :
      (run s (j+P)).pos.1=(run s j).pos.1+4 :=
    congrArg Prod.fst (h j (Nat.zero_le _)).1
  have hz (i : Nat) : (run s (P*k+i)).pos.1=(run s i).pos.1+4*(k:Int) := by
    simpa only [Nat.zero_add, Int.mul_comm] using x_period_blocks hx k i
  cases d
  · exact hz i
  · unfold cutOf
    simp only [↓reduceIte]
    rw [show P*k+i+1=P*k+(i+1) by omega,hz]

private theorem dir_shift {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (4,y)) (i k : Nat) :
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
theorem four_cut_histogram {s : State} {P : Nat} {y X : Int} {d : Bool}
    (h : HighwayFrom s 0 P (4,y)) (hp : 0<P)
    (hX : ∀ i<P, cutOf s i d≤X) :
    ∃ M : Nat, ∀ N≥M, (cutTimes s N X d).length=(fourPhases s P X d).length := by
  let f := fun i : Nat => P*((X-cutOf s i d)/4).toNat+i
  obtain ⟨M,hM⟩ := nat_size_of_fin_list (fourPhases s P X d) f
  refine ⟨M,fun N hN => Nat.le_antisymm ?_ ?_⟩
  · let l := (cutTimes s N X d).map (fun i => i%P)
    have hdecomp (i : Nat) : P*(i/P)+i%P=i := Nat.div_add_mod i P
    have hval (i : Nat) :
        cutOf s i d=cutOf s (i%P) d+4*((i/P:Nat):Int) := by
      simpa only [hdecomp,Int.mul_comm] using cutOf_shift h (i%P) (i/P) d
    have hnd : l.Nodup := by
      unfold l List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem (l:=cutTimes s N X d) ?_
        (List.filter_sublist.nodup List.nodup_range)
      intro i j hi hj hne he
      have hi' := (mem_four_times.1 hi).2.2
      have hj' := (mem_four_times.1 hj).2.2
      have hvi := hval i
      have hvj := hval j
      rw [he,hi'] at hvi
      rw [hj'] at hvj
      have hdiv : i/P=j/P := by omega
      exact hne (by have := hdecomp i; have := hdecomp j; rw [hdiv,he] at *; omega)
    have hsub : l⊆fourPhases s P X d := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hi
      obtain ⟨_,hdir,hcut⟩ := mem_four_times.1 hj
      have hd := dir_shift h (j%P) (j/P)
      rw [hdecomp,hdir] at hd
      have hval' := hval j
      rw [hcut] at hval'
      have hmod : cutOf s (j%P) d%4=X%4 := by omega
      exact mem_fourPhases.2 ⟨Nat.mod_lt _ hp,hd.symm,hmod⟩
    simpa only [l,List.length_map] using hnd.length_le_of_subset hsub
  · let l := (fourPhases s P X d).map f
    have hfmod (i : Nat) (hi : i<P) : f i%P=i := by
      dsimp [f]
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi]
    have hnd : l.Nodup := by
      unfold l List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem (l:=fourPhases s P X d) ?_
        (List.filter_sublist.nodup List.nodup_range)
      intro i j hi hj hne he
      have e := congrArg (fun v=>v%P) he
      simp only [hfmod _ (mem_fourPhases.1 hi).1,hfmod _ (mem_fourPhases.1 hj).1] at e
      exact hne e
    have hsub : l⊆cutTimes s N X d := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hi
      obtain ⟨hjp,hdir,hmod⟩ := mem_fourPhases.1 hj
      have hef : f j<N := by have := hM j hj; omega
      let k := ((X-cutOf s j d)/4).toNat
      have hdiff : 0≤X-cutOf s j d := by have := hX j hjp; omega
      have hk : (k:Int)=(X-cutOf s j d)/4 := by
        dsimp [k]
        exact Int.toNat_of_nonneg (Int.ediv_nonneg hdiff (by decide))
      have he := cutOf_shift h j k d
      rw [hk] at he
      refine mem_four_times.2 ⟨hef,?_,?_⟩
      · change (run s (P*k+j+1)).dir=cutDir d
        rwa [dir_shift h]
      · change cutOf s (P*k+j) d=X
        omega
    simpa only [l,List.length_map] using hnd.length_le_of_subset hsub

#print axioms four_cut_histogram

end LangtonsAnt.FreshPieces
