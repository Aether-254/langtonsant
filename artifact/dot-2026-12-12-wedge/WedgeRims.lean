import WedgeDetector

/-! Separate forced rim regions in any nonstandard span-fourteen passage. -/
namespace LangtonsAnt.Oblique.Wedge
open DiagonalStrip

variable {good : Nat → Bool} {s : State} {N : Nat} {B X : Int}

theorem rims (htab : Corner.Safe good) (hw : s.pos.1 < X-5)
    (hf : ∀ p : Point, X-5 ≤ p.1 → s.board p = false)
    (floor : ∀ i, i ≤ N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+10 →
      B ≤ weight (run s i).pos)
    (roof : ∀ i, i ≤ N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
      weight (run s i).pos ≤ B+14)
    (he : X+17 ≤ (run s N).pos.1) (hn : ¬ EventuallyStandard s) :
    (B+1)%2 = axisParity s ∧
    (∃ i, i ≤ N ∧ X-6 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+10 ∧
      weight (run s i).pos = B) ∧
    (∃ i, i ≤ N ∧ X ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+17 ∧
      weight (run s i).pos = B+14) := by
  have reject (Y : Int) (hp : Y%2 = axisParity s)
      (lo : ∀ i, i ≤ N → X-6 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+10 →
        Y ≤ weight (run s i).pos)
      (hi : ∀ i, i ≤ N → X ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+17 →
        weight (run s i).pos ≤ Y+14) : False := by
    obtain ⟨j,_,hj⟩ := finite htab hw hf hp lo hi he
    obtain ⟨t,ht⟩ := Subband.embedded_standard hj
    exact hn ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix ht⟩
  have hp : (B+1)%2 = axisParity s := by
    have hne : B%2 ≠ axisParity s := fun ha => reject B ha floor roof
    unfold axisParity at *
    omega
  refine ⟨hp,?_,?_⟩
  · apply Classical.byContradiction
    intro h
    apply reject (B+1) hp _ (fun i hi hx hx' => by have := roof i hi hx hx'; omega)
    intro i hi hx hx'
    have hne : weight (run s i).pos ≠ B := fun he => h ⟨i,hi,hx,hx',he⟩
    have := floor i hi hx hx'
    omega
  · apply Classical.byContradiction
    intro h
    apply reject (B-1) (by omega) (fun i hi hx hx' => by have := floor i hi hx hx'; omega)
    intro i hi hx hx'
    have hne : weight (run s i).pos ≠ B+14 := fun he => h ⟨i,hi,hx,hx',he⟩
    have := roof i hi hx hx'
    omega

theorem far_rims {S : Nat} (htab : Corner.Safe good) (hf : FiniteSupport s.board)
    (hs : ∀ t, S ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+14)
    (hn : ¬ EventuallyStandard s) :
    ∃ A : Int, ∀ X ≥ A, ∀ n : Nat, X+17 ≤ (run s (S+n)).pos.1 →
      (∃ i, S ≤ i ∧ i ≤ S+n ∧ X-6 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+10 ∧
        weight (run s i).pos = B) ∧
      (∃ i, S ≤ i ∧ i ≤ S+n ∧ X ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+17 ∧
        weight (run s i).pos = B+14) := by
  obtain ⟨A,hA,hw⟩ := fresh_east_cut (finiteSupport_run s hf S)
  refine ⟨A+5,fun X hx n he => ?_⟩
  have ht : ¬ EventuallyStandard (run s S) := by
    rintro ⟨T,v,hv,h⟩
    exact hn ⟨S+T,v,hv,WidthTen.standard_of_suffix h⟩
  have hb (i : Nat) : B ≤ weight (run (run s S) i).pos ∧
      weight (run (run s S) i).pos ≤ B+14 := by rw [←run_add]; exact hs _ (by omega)
  obtain ⟨_,⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := rims htab (X := X) (N := n)
    (by omega : (run s S).pos.1 < X-5) (fun p hp => hw p (by omega))
    (fun i _ _ _ => (hb i).1) (fun i _ _ _ => (hb i).2) (by rwa [←run_add]) ht
  exact ⟨⟨S+i,by omega,by omega,by rwa [run_add]⟩,
    ⟨S+j,by omega,by omega,by rwa [run_add]⟩⟩

end LangtonsAnt.Oblique.Wedge
