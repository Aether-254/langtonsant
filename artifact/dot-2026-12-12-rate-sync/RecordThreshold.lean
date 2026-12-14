import RecordDecode46

/-!
# The standard dictionary reaches its final size at length 46

All 104 phases occur even after deleting any finite prefix. After
the historical boundaries have stabilized, 104 candidates suffice at
every length and 103 suffice simultaneously at all lengths below 46.
-/
namespace LangtonsAnt.FinitePassage.Span.Sync

variable {s : State} {T n : Nat} {v : Point}

theorem full (h : StandardHighwayFrom s T v) (a b c d : Int) (hn : 46≤n) (U : Nat) :
    HasFactors s a b c d U n 104 := by
  obtain ⟨N,hN,hd⟩ := reconstruct h a b c d
  let f := fun i => factor s a b c d (N+U+i) n
  have hh : (List.range 104).Pairwise (fun i j => f i≠f j) := by
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj hij he
    have hj' := List.mem_range.mp hj
    have hk := congrArg decode he
    unfold f at hk
    rw [hd _ (by omega) _ hn,hd _ (by omega) _ hn] at hk
    omega
  refine ⟨(List.range 104).map f,List.nodup_iff_pairwise_ne.mpr
    (hh.map f (fun _ _ hf => hf)),by simp,?_⟩
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact ⟨N+U+i,by omega,rfl⟩

theorem saturation (h : StandardHighwayFrom s T v) (a b c d : Int) :
    ∃ N≥T, ∀ n, Covers s a b c d N n 104 ∧
      (n<46 → Covers s a b c d N n 103) ∧ (HasFactors s a b c d N n 104 ↔ 46≤n) := by
  obtain ⟨U,hc⟩ := (standard_period_iff h a b c d 104).mpr (Nat.dvd_refl _)
  obtain ⟨t,ht,_,_,he⟩ := ambiguous_late h a b c d (show 45<46 by decide) (U+T+102)
  let N := t-102
  have hN : U≤N := by dsimp [N];omega
  have hh : SignalCycle s a b c d N 104 := fun _ h' => hc _ (by omega)
  refine ⟨N,by dsimp [N];omega,fun n => ?_⟩
  have hl (hn : n<46) : Covers s a b c d N n 103 := by
    refine ⟨(List.range 103).map (fun i => factor s a b c d (N+i) n),by simp,?_⟩
    intro u hu
    apply List.mem_map.mpr
    let i := (u-N)%104
    have hi : i<104 := Nat.mod_lt _ (by decide)
    have hw : factor s a b c d (N+i) n=factor s a b c d u n := by
      apply factor_eq.mpr
      intro j _
      have hm := hh.iterate (T:=N+i+j) (by omega) ((u-N)/104)
      rw [show N+i+j+104*((u-N)/104)=u+j by dsimp [i];omega] at hm
      exact hm.symm
    by_cases h₁ : i<103
    · exact ⟨i,List.mem_range.mpr h₁,hw⟩
    refine ⟨102,List.mem_range.mpr (by decide),Eq.trans ?_ hw⟩
    rw [show N+i=t+1 by dsimp [N];omega,show N+102=t by dsimp [N];omega]
    exact factor_eq.mpr (fun j hj => factor_eq.mp he j (by omega))
  refine ⟨hh.cover (by decide) n,hl,?_,fun hn => full h a b c d hn N⟩
  intro hw
  exact Nat.le_of_not_lt (fun hn => Nat.not_le.mpr (by decide) (hw.le_cover (hl hn)))

theorem all_phases_iff (h : StandardHighwayFrom s T v) (a b c d : Int) (n : Nat) :
    (∀ U, HasFactors s a b c d U n 104) ↔ 46≤n := by
  obtain ⟨N,_,hs⟩ := saturation h a b c d
  exact ⟨fun hp => (hs n).2.2.mp (hp N),fun hn => full h a b c d hn⟩

end LangtonsAnt.FinitePassage.Span.Sync

#print axioms LangtonsAnt.FinitePassage.Span.Sync.full
#print axioms LangtonsAnt.FinitePassage.Span.Sync.saturation
#print axioms LangtonsAnt.FinitePassage.Span.Sync.all_phases_iff
