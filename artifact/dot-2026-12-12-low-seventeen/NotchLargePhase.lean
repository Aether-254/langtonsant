import LowFirstGuard

/-!
## Phase window for the seven-line corner

Use the same phase minima as the three-line calculation.  Looking back
eight standard periods gives exact control up to weight 48.  There are
32 placements: both coordinates in [−4,4], and at least one ≤ −3.
-/
namespace LangtonsAnt.LowBlack.WideNotch

def Near (c p : Point) := p.1 ≤ c.1+6 ∧ p.2 ≤ c.2+6
def Corner (c : Point) :=
  -4 ≤ c.1 ∧ c.1 ≤ 4 ∧ -4 ≤ c.2 ∧ c.2 ≤ 4 ∧ (c.1 ≤ -3 ∨ c.2 ≤ -3)


def block (k : Nat) := 12080 + 104*k
def anchor (k : Nat) : Point := (-56-2*(k : Int), -30-2*(k : Int))
def origin (k : Nat) : Point := subPoint (anchor k) (22,26)

private theorem blank_block (k : Nat) :
    AgreesBelow (weight (anchor k)) (run blank (block k))
      (translate (anchor k) highwaySeed.toState) := by
  induction k with
  | zero => exact blank_entry
  | succ k ih =>
    have hc := highwaySeed_certificate.translate (anchor k)
    rw [Int.zero_add] at hc
    have hb := hc.matches_forever ih 104
    have hr := hc.restart
    have he : addPoint (-2,-2) (anchor k) = anchor (k+1) := by
      apply Prod.ext <;> simp only [addPoint,anchor] <;> omega
    rw [translate_add,he] at hr
    rw [← run_add] at hb
    rw [show block (k+1) = block k + 104 by unfold block;omega]
    rw [show weight (anchor (k+1)) = weight (anchor k)+weight (-2,-2) by
      unfold weight anchor;dsimp;omega]
    exact (hb.weaken (by unfold weight;dsimp;omega)).trans hr

theorem stencil_pose (k : Nat) :
    addPoint (negPoint (origin k)) (run blank (block (k+8))).pos = (6,10) ∧
    (run blank (block (k+8))).dir = .north := by
  have h := blank_block (k+8)
  refine ⟨?_,h.dir⟩
  rw [h.pos]
  change addPoint _ (addPoint _ (0,0)) = _
  apply Prod.ext <;> simp only [addPoint,negPoint,origin,subPoint,anchor] <;> omega

theorem blank_stencil (k : Nat) :
    AgreesBelow 48 (translate (negPoint (origin k)) (run blank (block (k+8))))
      (run (translate (22,26) highwaySeed.toState) 832) := by
  have hc := highwaySeed_certificate.translate (anchor k)
  rw [Int.zero_add] at hc
  have h := (hc.matches_forever (blank_block k) 832).translate (negPoint (origin k))
  have he : addPoint (negPoint (origin k)) (anchor k) = (22,26) := by
    apply Prod.ext <;> simp only [origin,negPoint,subPoint,addPoint] <;> omega
  rw [← run_add,show block k + 832 = block (k+8) by unfold block;omega,
    ← translate_run (negPoint (origin k)) (translate (anchor k) _),translate_add,he,
    show weight (anchor k) + weight (negPoint (origin k)) = 48 by
      simp only [weight,negPoint,origin,subPoint];omega] at h
  exact h

private theorem phase_pos (k j : Nat) :
    (run blank (block k+j)).pos = subPoint (probe j).pos (2*(k : Int),2*(k : Int)) := by
  induction k with
  | zero => simpa only [block,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,
      subPoint,Int.sub_zero] using (probe_correct j).1
  | succ k ih =>
    rw [show block (k+1)+j = block k+j+104 by unfold block;omega,
      (blank_highway _ (by unfold block;omega)).1,ih]
    apply Prod.ext <;> simp only [subPoint] <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem minima :
    (probe 95).pos.1 = -60 ∧ (probe 48).pos.2 = -38 ∧
      ∀ j : Fin 104, -60 ≤ (probe j.val).pos.1 ∧ -38 ≤ (probe j.val).pos.2 := by
  decide +kernel

private def candidate (z : Point) (u : Nat) :=
  (anchor u).1 ≤ z.1+10 ∧ (anchor u).2 ≤ z.2+14

private theorem first {z : Point} {u : Nat} (hc : candidate z u) :
    ∃ a ≤ u, candidate z a ∧ ∀ b < a, ¬ candidate z b := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : ∃ b < u, candidate z b
    · obtain ⟨b,hb,ht⟩ := h
      obtain ⟨a,ha,hx,hy⟩ := ih b hb ht
      exact ⟨a,by omega,hx,hy⟩
    · exact ⟨u,Nat.le_refl _,hc,fun b hb ht => h ⟨b,hb,ht⟩⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1500000 in
theorem locate {z : Point} {i : Nat} (hz : z.1 ≤ -100)
    (hi : 12080 ≤ i) (hm : Near z (run blank i).pos)
    (hb : ∀ j ≤ i, NorthEast z (run blank j).pos) :
    ∃ k, block (k+8) ≤ i ∧ Corner (subPoint z (origin k)) := by
  let u := (i-12080)/104
  let r := (i-12080)%104
  have hd : i = block u + r := by unfold block u r;omega
  have hu : candidate z u := by
    rw [hd,phase_pos] at hm
    have ha := minima.2.2 ⟨r,by unfold r;omega⟩
    dsimp only at ha
    simp only [Near,subPoint] at hm
    simp only [candidate,anchor]
    omega
  obtain ⟨a,ha,hc,he⟩ := first hu
  have hl : 8 ≤ a := by simp only [candidate,anchor] at hc;omega
  obtain ⟨k,rfl⟩ : ∃ k, a = k+8 := ⟨a-8,by omega⟩
  have ht : block (k+8) ≤ i := by unfold block at hd ⊢;omega
  have hx := hb (block (k+7)+95) (by unfold block at ht ⊢;omega)
  have hy := hb (block (k+7)+48) (by unfold block at ht ⊢;omega)
  have hs := he (k+7) (by omega)
  rw [phase_pos] at hx hy
  simp only [NorthEast,subPoint,minima.1,minima.2.1] at hx hy
  refine ⟨k,ht,?_⟩
  simp only [candidate,anchor] at hc hs
  simp only [Corner,subPoint,origin,anchor]
  omega

end LangtonsAnt.LowBlack.WideNotch
