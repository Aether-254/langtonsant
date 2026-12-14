import LightCertified

/-!
# The two exterior lane classes of a thin pair

A thin pair has just two white visits in its central even row. They
use different translation classes. Looking outwards from the lower
thin row, this separates a pair of east exits from a pair of south
entries. This separation will force two distinct black visits there.
-/

namespace LangtonsAnt.OddTransit.Light
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

def lane (P : Nat) (r : Nat → Bool) (i : Nat) := (wordPos r i).1 % (wordDrift P r).1
def right (P : Nat) (r : Nat → Bool) (x : Int) := (x+1) % (wordDrift P r).1

theorem same_lane_iff (hz : layer (wordDrift P r) = 0) :
    Drift.SameClass (wordDrift P r) (wordPos r i) (wordPos r j) ↔
      atRow r i = atRow r j ∧ lane P r i = lane P r j := by
  constructor
  · intro hc
    refine ⟨layer_eq_of_sameClass hz hc,?_⟩
    obtain ⟨z,h⟩ := hc
    unfold lane
    rw [h]
    simp only [addPoint,scalePoint,Int.add_mul_emod_self_right]
  · rintro ⟨he,hl⟩
    have h := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hl.symm)
    obtain ⟨z,h⟩ := h
    have hv : (wordDrift P r).2 = -(wordDrift P r).1 := by unfold layer weight at hz;omega
    unfold atRow layer weight at he
    refine ⟨z,?_⟩
    apply Prod.ext <;> simp only [addPoint,scalePoint,hv,Int.neg_mul,Int.mul_comm z] <;> omega

theorem lane_prior_eq (h : predecessor P r i j) : lane P r i = lane P r j :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (lane_prior h))

theorem turn_right_ne (hk : 2 ≤ (wordDrift P r).1) (i : Nat) :
    right P r (lane P r i) ≠ lane P r i := by
  unfold right lane
  rw [Int.emod_add_emod]
  intro he
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  rw [show (wordPos r i).1+1-(wordPos r i).1=(1:Int) by omega] at hd
  have := Int.eq_one_of_dvd_one (by omega) hd
  omega

theorem right_inject {i j : Nat} (he : right P r (lane P r i) = right P r (lane P r j)) :
    lane P r i = lane P r j := by
  unfold right lane at he
  rw [Int.emod_add_emod,Int.emod_add_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero] at he
  rw [show (wordPos r i).1+1-((wordPos r j).1+1)=(wordPos r i).1-(wordPos r j).1 by omega] at he
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr he

theorem lane_vertical (hi : i < P) (ho : outDir r i = .north ∨ outDir r i = .south) :
    lane P r (nextPhase P i) = lane P r i := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  have hd := lane_step hi r
  rcases ho with h|h <;> simpa [h,stepX] using hd

theorem lane_east (hi : i < P) (ho : outDir r i = .east) :
    right P r (lane P r i) = lane P r (nextPhase P i) := by
  unfold right lane
  rw [Int.emod_add_emod,eq_comm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hd := lane_step hi r
  rw [ho] at hd
  change (wordDrift P r).1 ∣ (wordPos r (nextPhase P i)).1-(wordPos r i).1-1 at hd
  rw [show (wordPos r (nextPhase P i)).1-((wordPos r i).1+1)=
    (wordPos r (nextPhase P i)).1-(wordPos r i).1-1 by omega]
  exact Int.emod_eq_zero_of_dvd hd

theorem lane_west (hi : i < P) (ho : outDir r i = .west) :
    right P r (lane P r (nextPhase P i)) = lane P r i := by
  unfold right lane
  rw [Int.emod_add_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hd := lane_step hi r
  rw [ho] at hd
  change (wordDrift P r).1 ∣ (wordPos r (nextPhase P i)).1-(wordPos r i).1- -1 at hd
  rw [show (wordPos r (nextPhase P i)).1+1-(wordPos r i).1=
    (wordPos r (nextPhase P i)).1-(wordPos r i).1- -1 by omega]
  exact Int.emod_eq_zero_of_dvd hd

/-- Distinct phases in the same translation class force a black read
    there, irrespective of the rank order in the chosen period. -/
theorem black_in_class (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hi : i < P) (hj : j < P) (he : atRow r i = atRow r j) (hl : lane P r i = lane P r j)
    (hn : i ≠ j) :
    ∃ k, k < P ∧ atRow r k = atRow r i ∧ lane P r k = lane P r i ∧ r k = true := by
  have hc := (same_lane_iff hz).mpr ⟨he,hl⟩
  have hm : i ∈ Drift.classPhases (wordDrift P r) P r (wordPos r i) :=
    Drift.mem_classPhases.mpr ⟨hi,Drift.SameClass.refl _ _⟩
  have hm' : j ∈ Drift.classPhases (wordDrift P r) P r (wordPos r i) :=
    Drift.mem_classPhases.mpr ⟨hj,hc.symm⟩
  have hn' : Drift.stableRank P r i ≠ Drift.stableRank P r j :=
    fun h₀ => hn (Drift.stableRank_injective_on_class rfl h.2.1 hm hm' h₀)
  have h₁ := Drift.stableRank_lt_class_length rfl h.2.1 hm
  have h₂ := Drift.stableRank_lt_class_length rfl h.2.1 hm'
  obtain ⟨k,hk,hr⟩ := Drift.stableRank_surjective_on_class (r:=1) (c:=wordPos r i)
    rfl h.2.1 (by omega)
  obtain ⟨hkP,hkc⟩ := Drift.mem_classPhases.mp hk
  obtain ⟨hkE,hkL⟩ := (same_lane_iff hz).mp hkc
  exact ⟨k,hkP,hkE,hkL,by rw [Drift.consistentWord_stableRank_color h hkP,hr];rfl⟩

namespace Band
open Node
variable (A : Band P r t) (hk : 2 ≤ (wordDrift P r).1)
include A hk

theorem two : A.flow.Draw [] [] := by
  obtain ⟨l,r',g⟩ := A.flow.draw
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (empty_of_scan checked g.white g.nodup (A.accept hk g))
  exact g

theorem center_white : ∀ i, i<P → atRow r i=t+1 → r i=false := by
  apply A.fresh (A.two hk)
  intro e he
  simp [edges,path,start,finish,arcs] at he
  rcases he with rfl | rfl <;> rfl

theorem distinct : lane P r (A.phase U) ≠ lane P r (A.phase D) := by
  intro he
  have h₁ : atRow r (A.middle U) = t+1 := (A.into U).mp (A.starts (.inl rfl))
  have h₂ : atRow r (A.middle D) = t+1 := (A.into D).mp (A.starts (.inr rfl))
  have hl : lane P r (A.middle U) = lane P r (A.middle D) :=
    (lane_vertical (A.lt U) (A.out_axis U)).trans
      (he.trans (lane_vertical (A.lt D) (A.out_axis D)).symm)
  have hn : A.middle U ≠ A.middle D := by
    intro hm
    have hh := congrArg (prevPhase P) hm
    unfold middle at hh
    rw [prevPhase_nextPhase (A.lt U),prevPhase_nextPhase (A.lt D)] at hh
    have := A.inject hh
    contradiction
  obtain ⟨k,hkP,he',_,hc⟩ :=
    black_in_class A.word A.zero (A.middle_lt U) (A.middle_lt D) (h₁.trans h₂.symm) hl hn
  rw [A.center_white hk k hkP (he'.trans h₁)] at hc
  contradiction

theorem offset : lane P r A.lo.up ≠ right P r (lane P r A.lo.down) := by
  have p : A.link D C := (A.two hk).sound (e:=(D,C)) (by simp [edges,path,start,finish,arcs])
  have ho : outDir r (A.middle D) = .west := A.gap_out p
  have he := lane_west (A.middle_lt D) ho
  rw [p.2] at he
  have hd : lane P r (A.middle D) = lane P r (A.phase D) :=
    lane_vertical (A.lt D) (A.out_axis D)
  exact fun hx => A.distinct hk (hx.trans (he.trans hd))

end Band
end LangtonsAnt.OddTransit.Light
