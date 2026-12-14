import PressureFaces
import PressureFlank
import TwinGeometry

/-!
# Directional pressure for unrestricted two-lane diagonal words

`count P r t s` is the number of departures from row t toward sign s,
equally the number of arrivals from that side. A concentrated side has
all its incidents in a single translation class, without imposing any
restriction on the other side. In this case the two lanes at the next
row face opposite one-way loads. This determines the through count
there and forces a second lower bound two rows away.
-/

namespace LangtonsAnt.RankPorts.Pressure
open TwoCellDiagonal Peek TwinWall OddTransit Wall Spark
open Light (neighbor)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

def Concentrated (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) : Prop :=
  ∃ l, ∀ i ∈ layerPhases P r t, alpha r i = s ∨ beta r i = s → lane (wordPos r i) = l

private theorem separated (w : Word) (hf : Concentrated w.P w.read t s) :
    Split (face w (!s) (t+sign s)) := by
  obtain ⟨l, hl⟩ := hf
  have emp (a : Bool) : (w.pins s t a (!l)).length = 0 := by
    rw [lane_count]
    apply List.countP_eq_zero.mpr
    intro i hi he
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp he
    have h₂ := hl i hi (by cases a; exact .inr (beq_iff_eq.mp h₀);exact .inl (beq_iff_eq.mp h₀))
    simp [h₂] at h₁
  rw [transfer_face]
  have h₀ := emp true
  have h₁ := emp false
  cases l <;> cases parity t <;> simp [Split,shift,face,shape] at * <;> grind

private theorem row_at (w : Word) (t : Int) (s : Bool) :
    (visits w.P w.read t+2*bit (parity t))%4 ≠ 3 ∧
    count w.P w.read t s+2*bit (parity t) ≤ 3*count w.P w.read t (!s)+2 := by
  have ha := profile (match_faces w s t) (face_valid w s t)
  rw [face_total,face_total] at ha
  have ht : count w.P w.read t s+count w.P w.read t (!s) = visits w.P w.read t :=
    Spark.total _ _ _ _ _
  rw [ht] at ha
  exact ⟨ha.1,ha.2.1⟩

private theorem parity_shift (t : Int) (s : Bool) : parity (t+sign s) = !(parity t) := by
  by_cases he : t%2=0 <;> cases s <;> simp [parity,sign,he] <;> omega

private theorem far_at (w : Word) (hf : Concentrated w.P w.read t s) :
    3*count w.P w.read t s ≤ count w.P w.read (t+sign s) s + 2*bit (!(parity t)) ∧
    count w.P w.read (t+sign s) s + 2*bit (!(parity t)) ≤ 3*count w.P w.read t s+2 := by
  have h := saturated (match_faces w (!s) (t+sign s)) (face_valid w _ _) (separated w hf)
  rw [face_total,face_total,Bool.not_not,transfer_count,parity_shift] at h
  exact h

private theorem beyond_at (w : Word) (hf : Concentrated w.P w.read t s) :
    (parity t = false →
      4*count w.P w.read t s ≤ visits w.P w.read (neighbor t s)+3 ∧
      (count w.P w.read t s%3=0 → 4*count w.P w.read t s ≤ visits w.P w.read (neighbor t s)+2)) ∧
    (parity t = true →
      4*count w.P w.read t s ≤ visits w.P w.read (neighbor t s) ∧
      (4*count w.P w.read t s = visits w.P w.read (neighbor t s) → count w.P w.read t s%3=0)) := by
  have h := match_faces w (!s) (t+sign s)
  have k := match_faces w (!s) (neighbor t s)
  have hy := face_valid w (!s) (neighbor t s)
  have he : neighbor t s = t+sign s+sign s := by cases s <;> simp [neighbor,sign] <;> omega
  rw [Bool.not_not,parity_shift] at h
  rw [Bool.not_not,he,parity_shift,transfer_face w s (t+sign s),parity_shift,Bool.not_not] at k
  rw [he,transfer_face w s (t+sign s),parity_shift] at hy
  have hw : visits w.P w.read (neighbor t s) =
      Peek.total (shift (!(parity t)) (face w s (t+sign s))) +
      Peek.total (face w s (t+sign s+sign s)) := by
    rw [←parity_shift,←transfer_face,face_total,face_total,he]
    symm; unfold count; simpa only [Bool.not_not] using Spark.total w.P w.read (t+sign s+sign s) (beta w.read) (!s)
  rw [hw,←transfer_count w s t,←face_total w (!s) (t+sign s)]
  have hx := face_valid w (!s) (t+sign s)
  have hc := separated w hf
  constructor
  · intro ht;simp only [ht,Bool.not_false] at h k hy ⊢
    exact next_odd hx hc h k hy
  · intro ht;simp only [ht,Bool.not_true] at h k hy ⊢
    exact next_even hx hc h k hy

private theorem choose_word (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    ∃ w : Word, w.P = P ∧ w.read = r := by
  obtain ⟨w,hp,hr,_⟩ := TwinWall.choose h hd false 0 (by
    have := layerWidth_ge_two_of_layer_zero h (by rw [hd];rfl)
    omega)
  exact ⟨w,hp,hr⟩

theorem odd_row (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (ht : t%2=1) (s : Bool) :
    visits P r t %4 ≠ 3 ∧ count P r t s ≤ 3*count P r t (!s)+2 := by
  obtain ⟨w,rfl,rfl⟩ := choose_word h hd
  simpa [parity,bit,ht] using row_at w t s

theorem even_row (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (ht : t%2=0) (s : Bool) :
    visits P r t %4 ≠ 1 ∧ count P r t s ≤ 3*count P r t (!s) := by
  obtain ⟨w,rfl,rfl⟩ := choose_word h hd
  have hv := row_at w t s
  simp [parity,bit,ht] at hv
  omega

theorem odd_pressure (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (ht : t%2=1) (hf : Concentrated P r t s) :
    3*count P r t s ≤ count P r (t+sign s) s+2 ∧
    count P r (t+sign s) s ≤ 3*count P r t s ∧
    4*count P r t s ≤ visits P r (neighbor t s)+3 ∧
    (count P r t s%3=0 → 4*count P r t s ≤ visits P r (neighbor t s)+2) := by
  obtain ⟨w,rfl,rfl⟩ := choose_word h hd
  have hn := far_at w hf
  simp [parity,bit,ht] at hn
  exact ⟨hn.1,by omega,(beyond_at w hf).1 (by simp [parity,ht])⟩

theorem even_pressure (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (ht : t%2=0) (hf : Concentrated P r t s) :
    3*count P r t s ≤ count P r (t+sign s) s ∧
    count P r (t+sign s) s ≤ 3*count P r t s+2 ∧
    4*count P r t s ≤ visits P r (neighbor t s) ∧
    (4*count P r t s = visits P r (neighbor t s) → count P r t s%3=0) := by
  obtain ⟨w,rfl,rfl⟩ := choose_word h hd
  have hn := far_at w hf
  simp [parity,bit,ht] at hn
  exact ⟨hn.1,hn.2,(beyond_at w hf).2 (by simp [parity,ht])⟩

end LangtonsAnt.RankPorts.Pressure
