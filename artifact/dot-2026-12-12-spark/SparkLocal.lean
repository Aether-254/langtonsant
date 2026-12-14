import SparkEdges

/-!
# Four/five restrictions in physical row coordinates
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal
open Light (lane right Row Face Seam FourLabel)
open Wall (visits)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem sends_down (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (ho : t%2=1) (lo : Face P r t true)
    (hi : Face P r (t+2) false) : Sends P r t false := by
  let a : Seam P r t := ⟨h,hz,ho,lo,hi⟩
  intro i hm ci
  cases he : beta r i with
  | false => rfl
  | true =>
    rcases lo.cover i hm (.inr he) with e|e|e|e
    · rw [e,lo.up_black] at ci;contradiction
    · rw [e,lo.down_black] at ci;contradiction
    · rw [e] at he;exact (a.no_return Light.checked hk (x:=.a) (by decide) he).elim
    · rw [e] at he;exact (a.no_return Light.checked hk (x:=.b) (by decide) he).elim

theorem sends_up (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (ho : t%2=1) (lo : Face P r t true)
    (hi : Face P r (t+2) false) : Sends P r (t+2) true := by
  let a : Seam P r t := ⟨h,hz,ho,lo,hi⟩
  intro i hm ci
  cases he : beta r i with
  | true => rfl
  | false =>
    rcases hi.cover i hm (.inr he) with e|e|e|e
    · rw [e,hi.up_black] at ci;contradiction
    · rw [e,hi.down_black] at ci;contradiction
    · rw [e] at he;exact (a.no_return Light.checked hk (x:=.d) (by decide) he).elim
    · rw [e] at he;exact (a.no_return Light.checked hk (x:=.c) (by decide) he).elim

def Aligned {b : Bool} (q : Face P r t b) := lane P r q.up = right P r (lane P r q.down)

theorem lower (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t) (hu : t+2 < topLayer P r)
    (ho : t%2=1) (q : Face P r t true) (hv : visits P r (t+2) ≤ 5) :
    (Aligned q ↔ beta r q.wu=true) ∧ (Aligned q ↔ beta r q.wd=true) ∧
      ¬Sends P r (t+2) false := by
  by_cases he : FourLabel P r (t+2) false
  · obtain ⟨z⟩ := he
    have hd := sends_down h hz hk ho q z
    have hy := sends_up h hz hk ho q z
    let a : Seam P r t := ⟨h,hz,ho,q,z⟩
    have hn : ¬Aligned q := a.offset hk
    have e₁ := hd _ q.wu_mem q.wu_white
    have e₂ := hd _ q.wd_mem q.wd_white
    refine ⟨by simp [hn,e₁],by simp [hn,e₂],?_⟩
    intro no
    have ht := hy _ z.wu_mem z.wu_white
    rw [no _ z.wu_mem z.wu_white] at ht;contradiction
  obtain ⟨z,ez⟩ := extra_of_not_face h hz (by omega) hu (by omega) hv he
  let a : Scene P r t := ⟨h,hz,ho,core q,z.row,true,z.x,z.x_mem,z.x_white,ez,
    z.x_ne,core_shields q z.x,fun i hi _ => z.cover i hi⟩
  exact a.edge hk ok rfl

theorem upper (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t) (hu : t+2 < topLayer P r)
    (ho : t%2=1) (q : Face P r (t+2) false) (hv : visits P r t ≤ 5) :
    (Aligned q ↔ beta r q.wu=false) ∧ (Aligned q ↔ beta r q.wd=false) ∧
      ¬Sends P r t true := by
  by_cases he : FourLabel P r t true
  · obtain ⟨z⟩ := he
    have hd := sends_down h hz hk ho z q
    have hy := sends_up h hz hk ho z q
    let a : Seam P r t := ⟨h,hz,ho,z,q⟩
    have hn : ¬Aligned q := a.offset_high hk
    have e₁ := hy _ q.wu_mem q.wu_white
    have e₂ := hy _ q.wd_mem q.wd_white
    refine ⟨by simp [hn,e₁],by simp [hn,e₂],?_⟩
    intro no
    have ht := hd _ z.wu_mem z.wu_white
    rw [no _ z.wu_mem z.wu_white] at ht;contradiction
  obtain ⟨z,ez⟩ := extra_of_not_face h hz hl (by omega) ho hv he
  let a : Scene P r t := ⟨h,hz,ho,z.row,core q,false,z.x,z.x_mem,z.x_white,ez,
    z.x_ne,fun i hi _ => z.cover i hi,core_shields q z.x⟩
  exact a.reverse_edge hk ok rfl

theorem no_flanked (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t) (hu : t+4 < topLayer P r)
    (ho : t%2=1) (ha : visits P r t ≤ 5) (hc : visits P r (t+4) ≤ 5) :
    5 ≤ visits P r (t+2) := by
  by_cases hm : 5 ≤ visits P r (t+2)
  · exact hm
  have h₄ : (layerPhases P r (t+2)).length ≤ 4 := Nat.le_of_not_lt hm
  obtain ⟨q⟩ := Light.extract h hz (by omega) (by omega) (by omega) h₄
  have e₁ := (upper ok h hz hk hl (by omega) ho (q.face false) ha).1
  have e₂ := (lower ok h hz hk (by omega) (by omega) (by omega) (q.face true)
    (by rw [show t+2+2=t+4 by omega];exact hc)).1
  simp only [Aligned,Light.Row.face] at e₁ e₂
  grind

theorem no_alternate (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t) (hu : t+4 < topLayer P r)
    (ho : t%2=1) (ha : visits P r t ≤ 4) (hc : visits P r (t+4) ≤ 4) :
    6 ≤ visits P r (t+2) := by
  by_cases hm : 6 ≤ visits P r (t+2)
  · exact hm
  have hv : visits P r (t+2) ≤ 5 := by omega
  obtain ⟨a⟩ := Light.extract h hz hl (by omega) ho ha
  obtain ⟨c⟩ := Light.extract h hz (t:=t+2+2) (by omega) (by omega) (by omega)
    (by rw [show t+2+2=t+4 by omega];exact hc)
  have h₁ := (lower ok h hz hk hl (by omega) ho (a.face true) hv).2.2
  have h₂ := (upper ok h hz hk (by omega) (by omega) (by omega) (c.face false) hv).2.2
  obtain ⟨b,mb⟩ := Light.face_of_five h hz (by omega) (by omega) (by omega) hv
  cases b with
  | false =>
    obtain ⟨z⟩ := mb
    exact (h₂ (sends_up h hz hk ho (a.face true) z)).elim
  | true =>
    obtain ⟨z⟩ := mb
    exact (h₁ (sends_down h hz hk (by omega) z (c.face false))).elim

end LangtonsAnt.OddTransit.Spark
