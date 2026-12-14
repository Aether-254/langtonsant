import VaultCrest
import CertifiedWidthTwelve
import DawnBridge

namespace LangtonsAnt.RankPorts.Vault

private theorem no_standard_in_band {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hl : 138≤P) (hu : P≤146) : ¬ EventuallyStandard s := by
  rintro ⟨U,w,hw,hU⟩
  have hh := hU.1.period_dvd_of_diagonal104 hw h
  omega

/-- The short three-cell diagonal band has only two or three width
candidates. No assertion of realizability is made. -/
theorem short_diagonal_roster {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3) (hu : P≤146) :
    ∃ B W : Int, W%2=0 ∧
      ((P=138 ∧ (W=14 ∨ W=16)) ∨
        ((P=142 ∨ P=146) ∧ (W=14 ∨ W=16 ∨ W=18))) ∧
      ∀ n, T≤n → B≤transverse v (run s n).pos ∧ transverse v (run s n).pos≤B+W := by
  have hl := h.three_axis_lower hf (.inl hx)
  have hn := no_standard_in_band h hl hu
  obtain ⟨B,W,hpar,hprice,htrace⟩ := diagonal_range hf h hx hy
  have hw : 14≤W := by
    apply Classical.byContradiction
    intro hh
    apply hn
    apply (Twelve.Certified.oriented_span_thirteen_iff hf).2
    by_cases eq : v.1=v.2
    · refine ⟨.west,B,T,?_⟩
      intro n ht
      rw [rotate_run]
      have he (p : Point) : weight (rotatePoint .west p)=transverse v p := by
        simp [weight,rotatePoint,transverse,eq]; omega
      change B ≤ weight (rotatePoint .west (run s n).pos) ∧
        weight (rotatePoint .west (run s n).pos) ≤ B+13
      rw [he]
      have := htrace n ht
      omega
    · refine ⟨.north,B,T,?_⟩
      intro n ht
      rw [rotate_run]
      have he (p : Point) : weight (rotatePoint .north p)=transverse v p := by
        simp [weight,rotatePoint,transverse,eq]
      change B ≤ weight (rotatePoint .north (run s n).pos) ∧
        weight (rotatePoint .north (run s n).pos) ≤ B+13
      rw [he]
      have := htrace n ht
      omega
  have hp := h.x_clock
  change (2*v.1-(P:Int))%4=0 at hp
  have hq : P%4=2 := by omega
  exact ⟨B,W,hpar,by omega,htrace⟩

#print axioms short_diagonal_roster
end LangtonsAnt.RankPorts.Vault
