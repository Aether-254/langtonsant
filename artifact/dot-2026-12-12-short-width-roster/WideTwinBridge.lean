import TwinGeometry
import WideExact128Bridge

namespace LangtonsAnt.RankPorts
open Packed
set_option maxHeartbeats 12000000

theorem WideWord.mass_twin_charge (w : WideWord) (s : Bool) (n : Nat) :
    w.mass s n=TwinWall.charge w.P w.read s n := by
  symm
  unfold TwinWall.charge WideWord.mass WideWord.cost
  apply split_count
  intro i _
  change (if decide (w.height s i<n ∧ w.height s i<w.height s (i+1))
          then 1 else 0) = _
  rw [w.height_step]
  simp only [Bool.and_eq_true,decide_eq_true_eq,WideWord.heads_iff]
  cases parity (layer (wordPos w.read i)) <;>
    by_cases ht : w.height s i < n <;> by_cases hx : beta w.read i = s <;>
    simp [ht,hx] <;> omega

theorem WideWord.lower_nine (w : WideWord) (h : TwinWall.lowerWork.good)
    (hw : 9≤w.span) : 37≤w.mass false 9 := by
  rw [w.mass_twin_charge]
  have hs := w.span_cast
  exact TwinWall.lower_nine_of_check h w.ok w.drift (by unfold layerWidth; omega)

theorem WideWord.top_seven_of_lower_nine (w : WideWord)
    (hw : 16≤w.span) (hb : 37≤w.mass false 9) :
    w.mass true 7+37≤w.P/2 := by
  have he := w.cost_split true (d:=7) (n:=w.span-7) (by omega) true
  have hf := w.cost_split true (d:=7) (n:=w.span-7) (by omega) false
  have hg := w.mass_gap false (d:=9) (n:=w.span-7) (by omega) (by omega)
  have hp := w.period
  have hx := w.pos
  simp [WideWord.mass,WideWord.money] at he hf hg hb ⊢
  omega

open WideSight in
theorem width132_w16_of_twin
    (hcheap : ∀ s, (Query.mk s true).verify 7 start=true)
    (htop : (Query.mk true false).verify 13 start=true)
    (hlower : TwinWall.lowerWork.good)
    {w : Nat→Bool} (hc : ConsistentWord 132 w) (hd : wordDrift 132 w=(2,-2)) :
    layerWidth 132 w≤14 := by
  let u : WideWord := ⟨132,w,hc,hd,horizon,by decide,0,hc.period_pos⟩
  have hb := u.span_even
  have hs : u.span≤14 := by
    by_cases hw : 16≤u.span
    · have ha : Cover := by
        apply verified_cover _ hcheap
        intro s; cases s <;> decide +kernel
      have hmass := u.top_seven_of_lower_nine hw (u.lower_nine hlower (by omega))
      have hP : u.P=132 := rfl
      have ht : u.mass true 7≤quota true := by
        simp [hP,quota] at hmass ⊢
        omega
      obtain ⟨j,hj,hcut⟩ := WideBand.seam u true
      obtain ⟨f,hor⟩ := (WideBand.recut u j hj).view_order true
      exact False.elim (wide_top_only_dead ha htop (WideBand.recut u j hj)
        rfl (show 14≤u.span by omega) f hcut hor ht)
    · omega
  change (layerWidth 132 w).toNat≤14 at hs
  omega

#print axioms WideWord.mass_twin_charge
#print axioms WideWord.lower_nine
#print axioms WideWord.top_seven_of_lower_nine
#print axioms width132_w16_of_twin
end LangtonsAnt.RankPorts
