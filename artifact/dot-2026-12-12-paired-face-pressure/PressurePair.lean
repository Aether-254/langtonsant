import PressureSlope

/-! # An adjacent minimum pair requires heavy outer flanks -/

namespace LangtonsAnt.RankPorts.Pressure
open TwoCellDiagonal OddTransit Wall
open Spark (Sends)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem coincide (hd : wordDrift P r = (2,-2)) (q : Light.Row P r t)
    (he : Light.lane P r q.up ≠ Light.right P r (Light.lane P r q.down)) :
    ∀ i ∈ layerPhases P r t, lane (wordPos r i) = lane (wordPos r q.up) := by
  have ha := Light.lane_prior_eq q.wu_pre
  have hb := Light.lane_prior_eq q.wd_pre
  simp only [Light.lane,Light.right,hd] at he ha hb
  have hc : (wordPos r q.down).1 % 2 = (wordPos r q.up).1 % 2 := by omega
  intro i hi
  rcases q.cover i hi with h|h|h|h <;> simp only [h,lane,hc,←ha,←hb]

private theorem three (q : Light.Row P r t) (hs : Sends P r t s)
    (hm : visits P r t = 4) :
    count P r t s = 3 ∧ count P r t (!s) = 1 := by
  have sum : count P r t s + count P r t (!s) = visits P r t := Spark.total _ _ _ _ _
  have one : 1 ≤ count P r t (!s) := by
    cases s
    · apply List.length_pos_of_mem (a:=q.up)
      exact List.mem_filter.mpr ⟨q.up_mem,by simp [q.up_beta]⟩
    · apply List.length_pos_of_mem (a:=q.down)
      exact List.mem_filter.mpr ⟨q.down_mem,by simp [q.down_beta]⟩
  have lo : 3 ≤ count P r t s := by
    have hu := hs q.wu q.wu_mem q.wu_white
    have hd := hs q.wd q.wd_mem q.wd_white
    obtain ⟨j,hj,hb,hc⟩ : ∃ j ∈ layerPhases P r t, beta r j = s ∧ r j = true := by
      cases s
      · exact ⟨q.down,q.down_mem,q.down_beta,q.down_black⟩
      · exact ⟨q.up,q.up_mem,q.up_beta,q.up_black⟩
    have hn : [j,q.wu,q.wd].Nodup := by
      have := q.wu_white
      have := q.wd_white
      have := q.sep
      simp;grind
    apply hn.length_le_of_subset
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact List.mem_filter.mpr ⟨hj,beq_iff_eq.mpr hb⟩
    · exact List.mem_filter.mpr ⟨q.wu_mem,beq_iff_eq.mpr hu⟩
    · exact List.mem_filter.mpr ⟨q.wd_mem,beq_iff_eq.mpr hd⟩
  omega

structure Flank (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) : Prop where
  single : ∃ l, ∀ i ∈ layerPhases P r t, lane (wordPos r i) = l
  outside : count P r t s = 3
  inside : count P r t (!s) = 1
  following : 7 ≤ count P r (t+sign s) s ∧ count P r (t+sign s) s ≤ 9
  weight : 10 ≤ visits P r (Light.neighbor t s)

private theorem flank (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (q : Light.Row P r t)
    (he : Light.lane P r q.up ≠ Light.right P r (Light.lane P r q.down))
    (hs : Sends P r t s) (ht : t%2=1) (hm : visits P r t=4) : Flank P r t s := by
  have ha := coincide hd q he
  have hf : Concentrated P r t s := ⟨_, fun i hi _ => ha i hi⟩
  obtain ⟨h₁,h₂,_,h₃⟩ := odd_pressure h hd ht hf
  obtain ⟨h₄,h₅⟩ := three q hs hm
  exact ⟨⟨_,ha⟩,h₄,h₅,by omega,by omega⟩

/-- Both exterior odd rows carry at least ten visits, not merely five.
    In particular such a pair cannot be next to either rigid wall. -/
theorem four_pair (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : botLayer P r < t) (hu : t+2 < topLayer P r) (ht : t%2=1)
    (hlo : visits P r t=4) (hhi : visits P r (t+2)=4) :
    Flank P r t false ∧ Flank P r (t+2) true := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  obtain ⟨a⟩ := Light.extract h hz hl (by omega) ht (Nat.le_of_eq hlo)
  obtain ⟨b⟩ := Light.extract h hz (t:=t+2) (by omega) hu (by omega) (Nat.le_of_eq hhi)
  let A : Light.Seam P r t := ⟨h,hz,ht,a.face true,b.face false⟩
  exact ⟨flank h hd a (A.offset hk) (Spark.sends_down h hz hk ht A.lo A.hi) ht hlo,
    flank h hd b (A.offset_high hk) (Spark.sends_up h hz hk ht A.lo A.hi) (by omega) hhi⟩

theorem four_pair_mass (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hl : botLayer P r < t) (hu : t+2 < topLayer P r) (ht : t%2=1)
    (hlo : visits P r t=4) (hhi : visits P r (t+2)=4) :
    10 ≤ visits P r (t-2) ∧ 10 ≤ visits P r (t+4) ∧
    7 ≤ count P r (t-1) false ∧ 7 ≤ count P r (t+3) true := by
  obtain ⟨a,b⟩ := four_pair h hd hl hu ht hlo hhi
  exact ⟨a.weight,by rw [show t+4=t+2+2 by omega];exact b.weight,
    by rw [show t-1=t+sign false by simp [sign];omega];exact a.following.1,
    by rw [show t+3=t+2+sign true by simp [sign];omega];exact b.following.1⟩

end LangtonsAnt.RankPorts.Pressure
