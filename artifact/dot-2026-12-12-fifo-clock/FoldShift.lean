import FoldElapsed

/-!
# All translating periods of a synthesized seed

A further translating period of the seed, even one asserted only
after a preperiod, is exactly a return of the normalized list under
the column map. Its elapsed time and vertical drift are the two
cocycles at that return. This equivalence is relative to an already
successful input; it does not validate arbitrary cycles.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s u : State} {v w d : Point} {P Q T t : Nat} {l : List Int}

theorem Reference.compare_shift (h : Reference s t d u) (hh : HighwayFrom s T Q w) :
    Synced u s (T+Q) (T+t) (subPoint w d) := by
  intro n
  obtain ⟨⟨hp,hd,_⟩,_⟩ := h (T+Q+n)
  have hg := hh (T+t+n) (by omega)
  rw [show t+(T+Q+n)=T+t+n+Q by omega,hg.1] at hp
  rw [show t+(T+Q+n)=T+t+n+Q by omega,hg.2] at hd
  refine ⟨?_,hd.symm⟩
  rw [Prod.ext_iff] at hp
  apply Prod.ext <;> simp only [addPoint,subPoint] at hp ⊢ <;> omega

private theorem right_shift (ht : test v P l=true) (hh : HighwayFrom (seed P l) T Q w) :
    0≤w.1 := by
  let s := seed P l
  have hr : HighwayFrom (run s T) 0 Q w := by
    intro n _
    rw [←run_add,←run_add,←Nat.add_assoc]
    exact hh (T+n) (by omega)
  let k := (run s T).pos.1.toNat+1
  obtain ⟨hm,hp⟩ := test_positive ht
  have hx : 0≤(run s (T+(Q*k+0))).pos.1 :=
    ((test_tile ht).lift hp (Int.le_of_lt hm) _).1
  have he := congrArg Prod.fst (hr.word_blocks k 0).1
  rw [←run_add,run_zero] at he
  simp only [addPoint,scalePoint] at he
  by_cases hz : w.1<0
  · have hu := Int.mul_le_mul_of_nonneg_left (show w.1≤-1 by omega) (Int.natCast_nonneg k)
    rw [Int.mul_neg,Int.mul_one] at hu
    dsimp [k] at *
    omega
  omega

theorem test_shift_iff (ht : test v P l=true) :
    HighwayFrom (seed P l) T Q w ↔
      0≤w.1 ∧ climb P l w.1.toNat=l ∧
        elapsed P l w.1.toNat=Q ∧ winding P l w.1.toNat=w.2 := by
  constructor
  · intro hh
    have hw := right_shift ht hh
    have hr := test_elapsed_reference ht w.1.toNat
    have hs := hr.compare_shift hh
    have he : (subPoint w (w.1.toNat,winding P l w.1.toNat)).1=0*v.1 := by
      simp only [subPoint,Int.toNat_of_nonneg hw,Int.sub_self,Int.zero_mul]
    obtain ⟨hl,hy,hq⟩ := hs.rigid_clock (test_climb ht _).1 ht he
    simp only [subPoint,Int.zero_mul] at hy hq
    exact ⟨hw,hl,by omega,by omega⟩
  · rintro ⟨hw,hl,hq,hy⟩
    have hr := test_elapsed_reference ht w.1.toNat
    rw [Int.toNat_of_nonneg hw,hl,hq,hy,Prod.eta] at hr
    intro j _
    rw [Nat.add_comm j]
    exact ⟨(hr j).1.1,(hr j).1.2.1⟩

theorem test_shorter_iff (ht : test v P l=true) :
    (∃ (T Q : Nat) (w : Point), 0<Q ∧ Q<P ∧ HighwayFrom (seed P l) T Q w) ↔
      ∃ n, 0<n ∧ n<v.1.toNat ∧ climb P l n=l := by
  constructor
  · rintro ⟨T,Q,w,hq,hp,hh⟩
    obtain ⟨_,hl,he,_⟩ := (test_shift_iff ht).mp hh
    refine ⟨w.1.toNat,?_,?_,hl⟩
    · by_cases hz : w.1.toNat=0
      · rw [hz,elapsed] at he;omega
      omega
    · have hp' := test_elapsed ht
      rcases Nat.lt_trichotomy w.1.toNat v.1.toNat with h|h|h
      · exact h
      · rw [h] at he;omega
      · have := test_elapsed_strict ht h;omega
  · rintro ⟨n,hn,hsmall,hl⟩
    exact ⟨0,_,_,test_partial_shift ht hn hsmall hl⟩

#print axioms Reference.compare_shift
#print axioms test_shift_iff
#print axioms test_shorter_iff

end LangtonsAnt.FreshPieces.Fold
