import NotchPhase

/-!
# A first-contact obstruction with a buffered corner

After normalizing the comparison pose to (0,0), north, a long blank
prefix meeting a black cell in the southwest 3×3 corner cannot return
far to the right while staying north and east of that corner. Only
the adjacent 16×16 patch must be clear of other obstacles.
-/
namespace LangtonsAnt.LowBlack.Notch

private theorem contact_run {v : State} {i : Nat} (hc : BlackContact blank v i)
    {j : Nat} (hj : j ≤ i) :
    run v j = perturb v.board (run blank j) := by
  have he : perturb v.board blank = v := by
    simp [perturb,blank]
    have hp : v.pos = (0,0) := hc.pos
    have hd : v.dir = .north := hc.dir
    rw [← hp,← hd]
  have ht := run_perturb_avoids v.board blank j
    (fun t ht => hc.before t (by omega))
  rw [he] at ht
  exact ht

def Clear (z : Point) (v : State) :=
  ∀ p : Point, z.1 ≤ p.1 → p.1 ≤ z.1+15 → z.2 ≤ p.2 → p.2 ≤ z.2+15 →
    v.board p = true → Near z p

private theorem stencil_escape {v : State} {z : Point} {i k : Nat}
    (hc : BlackContact blank v i) (hv : Clear z v)
    (hj : block (k+4) ≤ i) (hk : Corner (subPoint z (origin k)))
    (hb : ∀ p, v.board p = true → NorthEast z p) :
    ∃ t ≤ 268, ¬ NorthEast z (run v (block (k+4)+t)).pos := by
  let u := translate (negPoint (origin k)) (run v (block (k+4)))
  have he := contact_run hc hj
  have hp : u.pos = (6,10) := by
    unfold u
    rw [he]
    exact (stencil_pose k).1
  have hd : u.dir = .north := by
    unfold u
    rw [he]
    simp only [translate,perturb]
    exact (stencil_pose k).2
  have hu : ∀ p, Inside p → ¬ Near (subPoint z (origin k)) p →
      u.board p = (run (translate (14,18) highwaySeed.toState) 416).board p := by
    intro p hi hn
    have hw : weight p ≤ 32 := by unfold Inside at hi;unfold weight;omega
    rw [← (blank_stencil k).board _ hw]
    have hw' : v.board (subPoint p (negPoint (origin k))) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have hl := hb _ hh
      apply hn
      simp only [NorthEast,subPoint,negPoint] at hl
      have ha : Near z (subPoint p (negPoint (origin k))) := by
        apply hv _ _ _ _ _ hh <;>
          simp only [Corner,subPoint,negPoint,Inside] at hk hi ⊢ <;> omega
      simp only [Near,subPoint,negPoint] at ha ⊢
      omega
    unfold u
    rw [he]
    simp [translate,perturb,hw']
  obtain ⟨t,ht,hx⟩ := notch_mask hk hp hd hu
  refine ⟨t,ht,?_⟩
  unfold u at hx
  rw [translate_run,← run_add] at hx
  simp only [NorthEast,translate,subPoint,addPoint,negPoint] at hx ⊢
  omega

theorem obstruction {v : State} {z : Point} {i n : Nat}
    (hc : BlackContact blank v i) (hi : 12080 ≤ i) (hin : i ≤ n)
    (hz : z.1 ≤ -100) (hm : Near z (run blank i).pos)
    (hv : Clear z v) (hs : ∀ p, v.board p = true → NorthEast z p)
    (hb : ∀ j ≤ n, NorthEast z (run v j).pos)
    (he : z.1+270 ≤ (run v n).pos.1) : False := by
  have ha (j : Nat) (hj : j ≤ i) : (run v j).pos = (run blank j).pos := by
    rw [contact_run hc hj]
    rfl
  have ht : i+268 ≤ n := by
    have hx := (run_displacement_bounds (run v i) (n-i)).2.1
    rw [← run_add,Nat.add_sub_of_le hin,ha i (Nat.le_refl _)] at hx
    unfold Near at hm
    omega
  obtain ⟨k,hk,hz'⟩ := locate hz hi hm (by
    intro j hj
    rw [← ha j hj]
    exact hb j (by omega))
  obtain ⟨t,hu,hx⟩ := stencil_escape hc hv hk hz' hs
  exact hx (hb _ (by omega))

end LangtonsAnt.LowBlack.Notch

