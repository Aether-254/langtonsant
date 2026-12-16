import BasinLaceSound

/-!
# Two intermediate block rates

The small plans strengthen the first-arrival estimates without
weakening the separate twelve-column theorem. Each witness costs
only the cover of the window supplied to it.
-/
namespace LangtonsAnt.Basin.Lace
open Oct

structure Checked : Prop where
  moat : Small
  six : Closed 5 5 6
  five : Closed 5 7 7
  seven : Closed 6 7 7

def Rule (w k q : Nat) :=
  ∀ {s : State} {X : Int} {N : Nat} {L : List Point},
    s.pos.1<X → Clear s X → X+(w:Int)≤(run s N).pos.1 →
    Covers s N L → Repay (bill L) X k q

variable {X : Int} {w q c w' q' : Nat} {f g : Int → Nat}

theorem single (hw : 0<w) (hh : q≤f X) : Repay f X w q := by
  refine ⟨1,Nat.le_refl _,hw,?_⟩
  simpa [cash] using hh

theorem raise (c : Nat) (hp : Repay f X w q)
    (h : ∀ i : Nat, i<w → f (X+i)+c≤g (X+i)) : Repay g X w (q+c) := by
  obtain ⟨k,hk,hw,ha⟩ := hp
  have aux (j : Nat) (hj : j≤w) : cash f X j+c*j≤cash g X j := by
    induction j with
    | zero => simp [cash]
    | succ j ih =>
      have := ih (by omega)
      have := h j (by omega)
      rw [cash,cash,Nat.mul_succ]
      omega
  have := aux k hw
  refine ⟨k,hk,hw,?_⟩
  rw [Nat.add_mul]
  omega

theorem Repay.mono (h : Repay f X w q) (hw : w≤w') (hq : q'≤q) :
    Repay f X w' q' := by
  obtain ⟨k,hk,hk',he⟩ := h
  exact ⟨k,hk,Nat.le_trans hk' hw,Nat.le_trans (Nat.mul_le_mul_right _ hq) he⟩

theorem Checked.first (h : Checked) : Rule 5 5 6 := by
  intro s X N L hs hc he hL
  by_cases h6 : Many s N X 6
  · exact single (by decide) (h6.charge hL)
  have ht : X+3≤(run s N).pos.1 := by omega
  have h5 : Many s N X 5 := Tier.five hs (fun p hp _ => hc p hp) ht
  obtain ⟨Y,hb⟩ := five_band hs hc ht h6
  apply h.six.block (Y:=Y) (by decide) hs hc he _ (h5.charge hL) hL
  intro z hz
  have := hb z hz
  omega

theorem Checked.second (h : Checked) : Rule 7 7 7 := by
  intro s X N L hs hc he hL
  by_cases h7 : Many s N X 7
  · exact single (by decide) (h7.charge hL)
  have ht : X+3≤(run s N).pos.1 := by omega
  by_cases h6 : Many s N X 6
  · obtain ⟨Y,hb⟩ := six_band h.moat hs hc ht h6 h7
    apply h.seven.block (Y:=Y) (by decide) hs hc he _ (h6.charge hL) hL
    intro z hz
    have := hb z hz
    omega
  have h5 : Many s N X 5 := Tier.five hs (fun p hp _ => hc p hp) ht
  obtain ⟨Y,hb⟩ := five_band hs hc ht h6
  apply h.five.block (Y:=Y) (by decide) hs hc he _ (h5.charge hL) hL
  intro z hz
  have := hb z hz
  omega

theorem last (a : Oct.Checked) : Rule 12 8 8 := by
  intro s X N L hs hc he hL
  obtain ⟨k,hk,hu,ha⟩ := a.local_block hs hc (by omega) hL
  exact ⟨k,hk,hu,by rwa [cash_value]⟩

end LangtonsAnt.Basin.Lace
