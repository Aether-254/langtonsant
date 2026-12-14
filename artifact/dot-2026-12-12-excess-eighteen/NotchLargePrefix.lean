import NotchCluster
import NotchLargeStrip

/-!
## The sparse seven-line test with a general standard prefix

Matching poses up to the first discrepancy determines every flip in
the translated stencil; all earlier visits are confined far from it.
The same calculation thus applies to nonblank comparison cores.
-/
namespace LangtonsAnt.LowBlack.WideNotch
open VirginCorner TraceHull

private theorem flips {s t : State} {p : Point} {n : Nat}
    (hh : s.board p = t.board p)
    (hp : ∀ i < n, (run s i).pos = (run t i).pos) :
    (run s n).board p = (run t n).board p := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    have h := ih (fun i hi => hp _ (by omega))
    rw [run_succ,run_succ]
    simp only [step,flip,hp n (by omega),h]

private theorem agree {v : State} {T L R : Nat} (h : Caps.Prefix v T L)
    (hr : 12080 ≤ R) (ht : -(R : Int) ≤ v.pos.1-T) {p : Point}
    (hp : p.1 < -(R : Int)) (hb : v.board p = false) {j : Nat} (hj : j ≤ L) :
    (run v (T+j)).board p = (run blank (12080+j)).board p := by
  rw [run_add,run_add]
  apply flips
  · have hv := untouched v T p (by
      intro i hi he
      have hh := (run_displacement_bounds v i).1
      rw [he] at hh;omega)
    have hw := untouched blank 12080 p (by
      intro i hi he
      have hh := (run_displacement_bounds blank i).1
      rw [he] at hh
      change 0 - (i : Int) ≤ p.1 at hh
      omega)
    rw [hv,hw,hb]
    rfl
  · intro i hi
    rw [← run_add,← run_add]
    exact (h i (by omega)).1

private theorem escape (cert : Certified) {v : State} {T L R k : Nat} {z g : Point}
    (h : Caps.Prefix v T L) (hr : 12080 ≤ R) (ht : -(R : Int) ≤ v.pos.1-T)
    (hz : z.1 ≤ -(R : Int)-2400)
    (hv : Clear z g v)
    (hj : block (k+8) ≤ 12080+L) (hk : Corner (subPoint z (origin k))) :
    ∃ t ≤ 2360, ¬ NorthEast z (run v (T+104*(k+8)+t)).pos := by
  let u := translate (negPoint (origin k)) (run v (T+104*(k+8)))
  have hj' : 104*(k+8) ≤ L := Nat.le_of_add_le_add_left hj
  have hh := h _ hj'
  have hp : u.pos = (6,10) := by
    simp only [u,translate,hh.1]
    exact (stencil_pose k).1
  have hd : u.dir = .north := by
    simp only [u,translate,hh.2]
    exact (stencil_pose k).2
  have hu : ∀ p, Inside p → ¬ Possible (xi (subPoint z (origin k))) (yi (subPoint z (origin k)))
        (xi (subPoint g (origin k))) (yi (subPoint g (origin k))) p →
      u.board p = (run (translate (22,26) highwaySeed.toState) 832).board p := by
    intro p hi hn
    have hw : weight p ≤ 48 := by unfold Inside at hi;unfold weight;omega
    rw [← (blank_stencil k).board _ hw]
    let q := subPoint p (negPoint (origin k))
    have hl : q.1 ≤ z.1+32 ∧ q.2 ≤ z.2+32 := by
      simp only [Corner,subPoint,negPoint,Inside,q] at hk hi ⊢;omega
    have hb : v.board q = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      have ha := hv q hl.1 hl.2 hb
      apply hn
      simp only [Possible,Slot,xi,yi,Band,subPoint,negPoint,Inside,Corner,q] at ha hi hk ⊢
      constructor <;> omega
    have hq := agree h hr ht (p := q) (by omega) hb hj'
    simp only [u,translate,block]
    exact hq
  obtain ⟨t,ht,hx⟩ := mask_exit cert hk hp hd hu
  refine ⟨t,ht,?_⟩
  unfold u at hx
  rw [translate_run,← run_add] at hx
  simp only [NorthEast,translate,subPoint,addPoint,negPoint] at hx ⊢
  omega

private theorem hull {v : State} {n R : Nat} {z : Point}
    (hfresh : ∀ p, (run v n).board p = true → Small R p)
    (h₀ : Small R v.pos) (he : Small R (run v n).pos)
    (hz : z.1 ≤ -(R : Int) ∧ z.2 ≤ -(R : Int))
    (hs : ∀ p, v.board p = true → NorthEast z p) (j : Nat) (hj : j ≤ n) :
    NorthEast z (run v j).pos := by
  have ha : ∀ p, Small R p → NorthEast z p := by
    intro p hp
    unfold NorthEast;unfold Small at hp;omega
  obtain ⟨a,_,hx,hy,ht⟩ := orthant v n j hj .south
  have hh : NorthEast z (run v a).pos := by
    rcases ht with ht | ht | ht
    · rw [ht];exact ha _ h₀
    · rw [ht];exact ha _ he
    · by_cases hm : v.board (run v a).pos = true
      · exact hs _ hm
      · apply ha
        apply hfresh
        cases hu : (run v n).board (run v a).pos <;> cases hw : v.board (run v a).pos <;>
          simp [hu,hw] at ht hm ⊢
  simp only [rotatePoint,NorthEast] at hx hy hh ⊢
  omega

/-- Generic obstruction: fresh final exterior and the local corner suffice,
regardless of how the corner was located. -/
theorem blocked_of_patch (cert : Certified) {v : State} {n R T L : Nat}
    (hfresh : ∀ p, (run v n).board p = true → Small R p)
    (h₀ : Small R v.pos) (he : Small R (run v n).pos)
    (hr : 12080 ≤ R) (ht : -(R : Int) ≤ v.pos.1-T)
    (hp : Caps.Prefix v T L) (hin : T+L ≤ n)
    (hf : (run blank (12080+L)).pos.1 ≤ -(R : Int)-2400 ∧
      (run blank (12080+L)).pos.2 ≤ -(R : Int)-2400)
    (hb : v.board (run blank (12080+L)).pos = true)
    (patch : ∃ z g, (∀ r, v.board r = true → NorthEast z r) ∧
      Near z (run blank (12080+L)).pos ∧ Clear z g v) : False := by
  obtain ⟨z,g,hs,hm,hv⟩ := patch
  have hz := hs _ hb
  unfold NorthEast at hz
  have hn : T+L+2360 ≤ n := by
    have hx := (run_displacement_bounds (run v (T+L)) (n-(T+L))).2.1
    rw [← run_add,Nat.add_sub_of_le hin,(hp L (Nat.le_refl _)).1] at hx
    unfold Small at he;omega
  have ha := hull hfresh h₀ he (z := z) ⟨by omega,by omega⟩ hs
  obtain ⟨k,hk,hz'⟩ := locate (by omega) (by omega) hm (by
    intro j hj
    by_cases hj' : j < 12080
    · have hx := run_displacement_bounds blank j
      rw [show blank.pos = (0,0) by rfl] at hx
      dsimp only at hx
      unfold NorthEast
      omega
    · obtain ⟨a,rfl⟩ : ∃ a, j = 12080+a := ⟨j-12080,by omega⟩
      rw [← (hp a (by omega)).1]
      exact ha _ (by omega))
  obtain ⟨t,hu,hx⟩ := escape cert hp hr ht (by omega) hv hk hz'
  have hk' : 104*(k+8) ≤ L := Nat.le_of_add_le_add_left hk
  exact hx (ha _ (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hk' T) hu) hn))

end LangtonsAnt.LowBlack.WideNotch
