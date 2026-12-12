import StripFourShortLow
import StripFourShortHigh
import StripFourScan

/-!
# Short boxes: check two complementary tables

For the lower side of depth d, index d+1 is charged. The upper side
gets the complementary index 11−d. At the outermost upper cut the
unused indices give the correction for the total height.
-/

namespace LangtonsAnt.StripFour.Tariff.Short
open Return

def signs (r : Row) : Bool :=
  (scan false 48 Low.rate Low.rate r .below 0 &&
   scan false 48 High.rate High.rate r .below 0) &&
  ((scan true 48 Low.rate High.rate r (.here true false) 0 &&
    scan true 48 Low.rate High.rate r (.here true true) 0) &&
   (scan true 48 Low.rate High.rate r (.here false false) 0 &&
    scan true 48 Low.rate High.rate r (.here false true) 0)) &&
  ((scan true 48 (Low.rate.next false) High.rate r .below 1 &&
    scan true 48 (Low.rate.next true) High.rate r .below 1) &&
   (scan true 48 Low.rate (High.rate.next false) r .above 1 &&
    scan true 48 Low.rate (High.rate.next true) r .above 1))

set_option maxHeartbeats 8000000 in
theorem coverage : ∀ x : Bool,
    covers 22 (root.next x) root (Low.rate.next x)=true ∧
    covers 22 (root.next x) root (High.rate.next x)=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_00 : ∀ c d : Bool, signs ⟨false,false,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_01 : ∀ c d : Bool, signs ⟨false,true,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_10 : ∀ c d : Bool, signs ⟨true,false,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_11 : ∀ c d : Bool, signs ⟨true,true,c,d⟩=true := by
  decide +kernel

theorem verified (a b c d : Bool) : signs ⟨a,b,c,d⟩=true := by
  cases a <;> cases b
  · exact signs_00 c d
  · exact signs_01 c d
  · exact signs_10 c d
  · exact signs_11 c d

structure Good (a : Rate) : Prop where
  live : a.live=true
  cover : ∀ x, covers 22 (root.next x) root (a.next x)=true
  checked : ∀ r, scan false 48 a a r .below 0=true

theorem low_good : Good Low.rate := by
  refine ⟨rfl,fun x => (coverage x).1,?_⟩
  intro r
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  exact h.1.1.1

theorem high_good : Good High.rate := by
  refine ⟨rfl,fun x => (coverage x).2,?_⟩
  intro r
  have h := verified r.a r.b r.c r.d
  simp only [signs,Bool.and_eq_true] at h
  exact h.1.1.2

end LangtonsAnt.StripFour.Tariff.Short
