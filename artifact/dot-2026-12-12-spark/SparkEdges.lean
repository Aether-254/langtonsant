import SparkBridge

/-!
# The two local consequences at a mixed seam

If the thin row points both return visits at the seam, its upward
and downward lanes are offset by one. If neither does, the offset
is forbidden. Also, its five-visit neighbor cannot point all three
white visits towards this seam.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Node
open Light (lane right atRow Row Face FourLabel)
open Wall (visits)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def Checked := ∀ z : Bool, scan z [] 5 = true

def Sends (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) : Prop :=
  ∀ i ∈ layerPhases P r t, r i = false → beta r i = s

theorem offset_iff (P : Nat) (r : Nat → Bool) (u d : Nat) :
    (wordDrift P r).1 ∣ (wordPos r d).1+1-(wordPos r u).1 ↔
      lane P r u = right P r (lane P r d) := by
  unfold right Light.lane
  rw [Int.emod_add_emod,eq_comm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact ⟨Int.emod_eq_zero_of_dvd,Int.dvd_of_emod_eq_zero⟩

namespace Scene
variable (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1)

theorem outcome (ok : Checked) {al : Bool} (hal : (A.meter hk).Aligned ↔ al=true)
    {l u : List Node} (g : A.flow.Draw l u) : result A.z al (l++u) = true := by
  have he := (A.occurs g (x:=zeta) (by decide)).mpr A.active
  exact result_of_scan (ok _) g.white g.nodup he (A.accept hk g hal)

include hk

theorem edge (ok : Checked) (ha : A.z=true) :
    (lane P r A.lo.up = right P r (lane P r A.lo.down) ↔ beta r A.lo.wu=true) ∧
    (lane P r A.lo.up = right P r (lane P r A.lo.down) ↔ beta r A.lo.wd=true) ∧
    ¬Sends P r (t+2) false := by
  classical
  let al := decide (lane P r A.lo.up = right P r (lane P r A.lo.down))
  have hal : (A.meter hk).Aligned ↔ al=true := by
    simp only [Meter.Aligned,meter,ha,↓reduceIte,phase,al,decide_eq_true_eq]
    exact offset_iff _ _ _ _
  obtain ⟨l,u,g⟩ := A.flow.draw
  have hr := A.outcome hk ok hal g
  simp only [result,ha,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hr
  obtain ⟨⟨ea,eb⟩,nh⟩ := hr
  constructor
  · rw [show lane P r A.lo.up = right P r (lane P r A.lo.down) ↔ al=true by simp [al],
      ← ea,decide_eq_true_eq]
    exact A.occurs g (x:=a) (by decide)
  constructor
  · rw [show lane P r A.lo.up = right P r (lane P r A.lo.down) ↔ al=true by simp [al],
      ← eb,decide_eq_true_eq]
    exact A.occurs g (x:=b) (by decide)
  · intro hs
    have ec := (A.occurs g (x:=c) (by decide)).mpr (hs _ A.hi.wd_mem A.hi.wd_white)
    have ed := (A.occurs g (x:=d) (by decide)).mpr (hs _ A.hi.wu_mem A.hi.wu_white)
    simp [ec,ed] at nh

theorem reverse_edge (ok : Checked) (ha : A.z=false) :
    (lane P r A.hi.up = right P r (lane P r A.hi.down) ↔ beta r A.hi.wu=false) ∧
    (lane P r A.hi.up = right P r (lane P r A.hi.down) ↔ beta r A.hi.wd=false) ∧
    ¬Sends P r t true := by
  classical
  let al := decide (lane P r A.hi.up = right P r (lane P r A.hi.down))
  have hal : (A.meter hk).Aligned ↔ al=true := by
    simp only [Meter.Aligned,meter,ha,Bool.false_eq_true,↓reduceIte,phase,al,decide_eq_true_eq]
    exact offset_iff _ _ _ _
  obtain ⟨l,u,g⟩ := A.flow.draw
  have hr := A.outcome hk ok hal g
  simp only [result,ha,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hr
  obtain ⟨⟨ec,ed⟩,nh⟩ := hr
  constructor
  · rw [show lane P r A.hi.up = right P r (lane P r A.hi.down) ↔ al=true by simp [al],
      ← ed,decide_eq_true_eq]
    exact A.occurs g (x:=d) (by decide)
  constructor
  · rw [show lane P r A.hi.up = right P r (lane P r A.hi.down) ↔ al=true by simp [al],
      ← ec,decide_eq_true_eq]
    exact A.occurs g (x:=c) (by decide)
  · intro hs
    have ea := (A.occurs g (x:=a) (by decide)).mpr (hs _ A.lo.wu_mem A.lo.wu_white)
    have eb := (A.occurs g (x:=b) (by decide)).mpr (hs _ A.lo.wd_mem A.lo.wd_white)
    simp [ea,eb] at nh

end Scene
end LangtonsAnt.OddTransit.Spark
