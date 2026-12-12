import FreshFlux

/-! New effective drift and period bounds for eventually captured orbits,
including a smaller finite word-length cap. -/
namespace LangtonsAnt.DiagonalStrip.Fresh

theorem east_of_period {s : State} {B : Int} {W T P : Nat} {m : Int}
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (hp : 0 < P) (hm : 0 < m) (hh : HighwayFrom s T P (m,-m)) :
    EscapesEast s := by
  rcases strip_escapes_one_end s B W hs with he|hw
  · exact he
  · obtain ⟨N,hN⟩ := hw (run s T).pos.1
    have h := hN (T+P*N) (by have := Nat.mul_le_mul_right N hp; omega)
    have hx := x_period_blocks (s := s) (T := T) (P := P) (m := m)
      (fun t ht => congrArg Prod.fst (hh t ht).1) N 0
    have hn : 0 ≤ (N:Int)*m := Int.mul_nonneg (by omega) (by omega)
    simp only [Nat.add_zero] at hx
    omega

theorem period_bound {s : State} {B : Int} {W T P : Nat} {m : Int}
    (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (hp : 0 < P) (hm : m ≠ 0) (hh : HighwayFrom s T P (m,-m)) :
    P ≤ m.natAbs * coefficient W := by
  have hnat (x : Int) (hx : 0 < x) : x.toNat = x.natAbs := by omega
  by_cases hpos : 0 < m
  · rw [← hnat m hpos]
    exact east_period hf hs (east_of_period hs hp hpos hh) hpos hh
  · have hneg : 0 < -m := by omega
    have hr := hh.rotate .south
    change HighwayFrom (rotateState .south s) T P (-m,-(-m)) at hr
    have hstrip (t : Nat) :
        -B-W ≤ weight (run (rotateState .south s) t).pos ∧
        weight (run (rotateState .south s) t).pos ≤ -B-W+W := by
      rw [rotate_run]
      obtain ⟨hlo,hhi⟩ := hs t
      change -B-(W:Int) ≤ -(run s t).pos.1 + -(run s t).pos.2 ∧
        -(run s t).pos.1 + -(run s t).pos.2 ≤ -B-(W:Int)+(W:Int)
      unfold weight at hlo hhi
      omega
    have ha := east_period (finiteSupport_rotate hf .south) hstrip
      (east_of_period hstrip hp hneg hr) hneg hr
    simpa only [hnat (-m) hneg, Int.natAbs_neg] using ha

/-- The coefficient applies to *any* exhibited translating period, not
only a period selected by the fresh-cut collision argument. -/
theorem period_of_eventual_strip {s : State} {B : Int} {W S T P : Nat} {m : Int}
    (hf : FiniteSupport s.board)
    (hs : ∀ t, S ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (hp : 0 < P) (hm : m ≠ 0) (hh : HighwayFrom s T P (m,-m)) :
    P ≤ m.natAbs * coefficient W := by
  have hh' : HighwayFrom (run s S) T P (m,-m) := by
    intro t ht
    rw [← run_add,← run_add,← Nat.add_assoc]
    exact hh (S+t) (by omega)
  apply period_bound (B := B) (finiteSupport_run s hf S) _ hp hm hh'
  intro t
  rw [← run_add]
  exact hs _ (by omega)

theorem span_ten_any_period {s : State} {B : Int} {S T P : Nat} {m : Int}
    (hf : FiniteSupport s.board)
    (hs : ∀ t, S ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+10)
    (hp : 0 < P) (hm : m ≠ 0) (hh : HighwayFrom s T P (m,-m)) :
    P ≤ m.natAbs * 138 := by
  simpa only [coefficient_ten] using period_of_eventual_strip (W := 10) hf hs hp hm hh

def periodCap (W : Nat) := quotaLimit W * coefficient W

theorem effective_bounds (s : State) (B : Int) (W S : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ t, S ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    ∃ t p : Nat, ∃ m : Int, 0 < p ∧ m ≠ 0 ∧ m.natAbs ≤ quotaLimit W ∧
      p ≤ m.natAbs * coefficient W ∧ p ≤ periodCap W ∧
      HighwayFrom s t p (m,-m) ∧ ∀ j, readColor s (t+j+p) = readColor s (t+j) := by
  obtain ⟨t,p,m,hp,hm,hm',hh,hr⟩ := eventual_strip_quota s B W S hf hs
  have hlim := period_of_eventual_strip hf hs hp hm hh
  exact ⟨t,p,m,hp,hm,hm',hlim,Nat.le_trans hlim (Nat.mul_le_mul_right _ hm'),hh,hr⟩

theorem periodCap_ten : periodCap 10 = 69560924271481843200 := by
  rw [periodCap,quota_ten,coefficient_ten]

#print axioms period_of_eventual_strip
#print axioms span_ten_any_period
#print axioms effective_bounds
#print axioms periodCap_ten
end LangtonsAnt.DiagonalStrip.Fresh
