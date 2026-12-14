import NotchLargeField

/-!
## A first-contact obstruction for the sparse 7×7 corner

Besides the first three columns and first three rows there can be
one extra column and one extra row. Inside that product the mask is
entirely arbitrary. No marks outside the 33×33 neighborhood are
queried by the local argument.
-/
namespace LangtonsAnt.LowBlack.WideNotch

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

def Band (a g x : Int) : Prop := x ≤ a+2 ∨ (x ≤ a+6 ∧ x = g)

def Clear (z g : Point) (v : State) :=
  ∀ p : Point, p.1 ≤ z.1+32 → p.2 ≤ z.2+32 → v.board p = true →
    Band z.1 g.1 p.1 ∧ Band z.2 g.2 p.2

private theorem stencil_escape (hc₀ : Certified) {v : State} {z g : Point} {i k : Nat}
    (hc : BlackContact blank v i) (hv : Clear z g v)
    (hj : block (k+8) ≤ i) (hk : Corner (subPoint z (origin k))) :
    ∃ t ≤ 2360, ¬ NorthEast z (run v (block (k+8)+t)).pos := by
  let u := translate (negPoint (origin k)) (run v (block (k+8)))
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
  have hu (p : Point) (hi : Inside p)
      (hn : ¬ Possible (xi (subPoint z (origin k))) (yi (subPoint z (origin k)))
        (xi (subPoint g (origin k))) (yi (subPoint g (origin k))) p) :
      u.board p = (run (translate (22,26) highwaySeed.toState) 832).board p := by
    have hw : weight p ≤ 48 := by unfold Inside at hi;unfold weight;omega
    rw [← (blank_stencil k).board _ hw]
    have hw' : v.board (subPoint p (negPoint (origin k))) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      apply hn
      have ha := hv (subPoint p (negPoint (origin k))) (by simp only [Corner,Inside,subPoint,negPoint] at hk hi ⊢;omega)
        (by simp only [Corner,Inside,subPoint,negPoint] at hk hi ⊢;omega) hh
      simp only [Possible,Slot,xi,yi,Band,subPoint,negPoint,Inside,Corner] at ha hi hk ⊢
      constructor <;> omega
    unfold u
    rw [he]
    simp [translate,perturb,hw']
  obtain ⟨t,ht,hx⟩ := mask_exit hc₀ hk hp hd hu
  refine ⟨t,ht,?_⟩
  unfold u at hx
  rw [translate_run,← run_add] at hx
  simp only [NorthEast,translate,subPoint,addPoint,negPoint] at hx ⊢
  omega

theorem obstruction (hc₀ : Certified) {v : State} {z g : Point} {i n : Nat}
    (hc : BlackContact blank v i) (hi : 12080 ≤ i) (hin : i ≤ n)
    (hz : z.1 ≤ -100) (hm : Near z (run blank i).pos)
    (hv : Clear z g v)
    (hb : ∀ j ≤ n, NorthEast z (run v j).pos)
    (he : z.1+2366 ≤ (run v n).pos.1) : False := by
  have ha (j : Nat) (hj : j ≤ i) : (run v j).pos = (run blank j).pos := by
    rw [contact_run hc hj]
    rfl
  have ht : i+2360 ≤ n := by
    have hx := (run_displacement_bounds (run v i) (n-i)).2.1
    rw [← run_add,Nat.add_sub_of_le hin,ha i (Nat.le_refl _)] at hx
    unfold Near at hm
    omega
  obtain ⟨k,hk,hz'⟩ := locate hz hi hm (by
    intro j hj
    rw [← ha j hj]
    exact hb j (by omega))
  obtain ⟨t,hu,hx⟩ := stencil_escape hc₀ hc hv hk hz'
  exact hx (hb _ (by omega))

end LangtonsAnt.LowBlack.WideNotch
