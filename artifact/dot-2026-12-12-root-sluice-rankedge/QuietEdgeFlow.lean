import QuietEdgeCap

/-!
# A unimodal unit-Lipschitz lower profile

The exact edge balance counts only transitions of the computed
profile. It does not assert that selected physical sites are
queried at those particular edges.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RangePower.Root.Phase (Hue part total part_lengths)
open RankClip (phase pulse left right series profile)
noncomputable section

variable {s : State} {xs : List Point} {n i : Nat}

theorem pulse_balance (n φ h i : Nat) :
    pulse n φ h i+tick true n φ h i=pulse n φ h (i+1)+tick false n φ h i := by
  have hh : left n φ h≤right n φ h := by unfold right;omega
  simp only [pulse,tick,endpoint,ite_true,Bool.false_eq_true,ite_false]
  split <;> split <;> split <;> split <;> omega

theorem balance (s : State) (n : Nat) (xs : List Point) (i : Nat) :
    profile s n xs i+edges s n xs true i=profile s n xs (i+1)+edges s n xs false i := by
  rw [profile,profile,edges,edges,←RankClip.plus,←RankClip.plus]
  exact RankClip.congr (fun _ _ _ _ => pulse_balance _ _ _ _)

theorem peak (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    profile s n xs n=xs.length := by
  have ht : series s n xs (fun _ _ => 1)=xs.length := by
    rw [RankClip.repetitions]
    simp only [Nat.mul_one,part_lengths]
  rw [←ht,profile]
  apply RankClip.congr
  intro C j hj hm
  obtain ⟨⟨_,hh⟩,_⟩ := RankClip.each hd hb C hj hm
  have := RankClip.endpoints hh
  exact ite_eq_left ⟨by omega,by omega⟩

theorem start_zero (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    profile s n xs 0=0 := by
  have hh := RankClip.pointwise hd hb 0
  have he : HueArea.changes s xs 0=[] := List.filter_eq_nil_iff.mpr (by simp)
  rw [HueArea.count,he,List.length_nil] at hh
  omega

theorem end_zero (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (hi : 2*n+3≤i) : profile s n xs i=0 := by
  have ht : series s n xs (fun _ _ => 0)=0 := by
    rw [RankClip.repetitions]
    simp [total]
  rw [←ht,profile]
  apply RankClip.congr
  intro C j hj hm
  obtain ⟨⟨_,hh⟩,_⟩ := RankClip.each hd hb C hj hm
  have := RankClip.endpoints hh
  exact ite_eq_right (by omega)

theorem rising (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (hi : i<n) :
    profile s n xs (i+1)=profile s n xs i+edges s n xs true i := by
  have := balance s n xs i
  have he := ends hd hb i
  rw [ite_eq_right (by omega : ¬n≤i)] at he
  omega

theorem falling (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (hi : n≤i) :
    profile s n xs i=profile s n xs (i+1)+edges s n xs false i := by
  have := balance s n xs i
  have he := starts hd hb i
  rw [ite_eq_right (by omega : ¬i<n)] at he
  omega

theorem lip (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (i : Nat) :
    profile s n xs i≤profile s n xs (i+1)+1 ∧
      profile s n xs (i+1)≤profile s n xs i+1 := by
  have := balance s n xs i
  have := combined hd hb i
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankEdge
