import TraceHull
import TiltTrim
import EastExcursionTrace
import BrinkReplay

/-!
The second overhanging column has only one northward vent. At height 14
an arrival must be east on white. At height 13 a south arrival also
reads white: a previous white north arrival would repeat the point above
the next column. Once a north step uses the black 13, the column seals.
-/
namespace LangtonsAnt.Twelve.Energy.Vent
open EastExcursionReplay

structure Rim (s : State) (D B : Int) : Prop where
  west : s.pos.1 < D-5
  fresh : ∀ p : Point, D-5 ≤ p.1 → s.board p=false
  axis : (B+1)%2=axisParity s
  low : ∀ i, D-5 ≤ (run s i).pos.1 → (run s i).pos.1 < D+2 →
    Brink.Clean s B i → B ≤ weight (run s i).pos
  cap : ∀ i, D ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+14
  roof : ∀ i, D+2 ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+12

def Sealed (s : State) (D B : Int) (t : Nat) :=
  ∀ i, t ≤ i → D+1 ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+12

variable {s : State} {D B : Int} {t u i j : Nat}

theorem Sealed.later (h : Sealed s D B t) (htu : t ≤ u) : Sealed s D B u :=
  fun i hi => h i (by omega)

theorem Rim.crest (r : Rim s D B) (hx : D ≤ (run s t).pos.1)
    (hh : weight (run s t).pos=B+14) :
    (run s t).dir=.east ∧ (run s t).board (run s t).pos=false := by
  have he : (run s t).dir=.east := by
    have hp := r.axis.trans (axisParity_run s t).symm
    unfold axisParity at hp
    rw [hh] at hp
    cases hd : (run s t).dir <;> rw [hd] at hp <;>
      simp only [Direction.horizontal,Bool.false_eq_true,↓reduceIte] at hp <;> first | rfl | omega | skip
    cases t with
    | zero => rw [run_zero] at hx;have := r.west;omega
    | succ t =>
      have hm : (run s (t+1)).pos = move (run s t).pos .west := by rw [←hd];rfl
      rw [hm] at hh hx
      simp only [move,weight] at hh hx
      have := r.cap t (by omega)
      unfold weight at this
      omega
  refine ⟨he,?_⟩
  cases hc : (run s t).board (run s t).pos
  · rfl
  have hm : (run s (t+1)).pos = move (run s t).pos .north := by
    change move _ (turn ((run s t).board (run s t).pos) (run s t).dir) = _
    rw [hc,he];rfl
  have h := r.cap (t+1) (by rw [hm];exact hx)
  rw [hm] at h
  simp only [move,weight] at hh h
  omega

theorem Rim.unique (r : Rim s D B) (hx : D ≤ (run s i).pos.1)
    (hh : weight (run s i).pos=B+14) (he : (run s j).pos=(run s i).pos) : i=j := by
  have hcolor (u : Nat) (_ : u < i+j+1) (hp : (run s u).pos=(run s i).pos) :
      (run s u).board (run s i).pos=false := by
    rw [←hp]
    exact (r.crest (by rw [hp];exact hx) (by rw [hp];exact hh)).2
  rcases TraceHull.fixed_read s _ _ _ hcolor with h|⟨_,_,k,_,_,hk⟩
  · exact (h i (by omega) rfl).elim
  exact (hk i (by omega) rfl).symm.trans (hk j (by omega) he)

theorem Rim.above (r : Rim s D B) (hx : D ≤ (run s t).pos.1)
    (hh : weight (run s t).pos=B+13) (hd : (run s t).dir=.south) :
    ∃ j, j+1=t ∧ (run s j).pos.1=(run s t).pos.1 ∧ weight (run s j).pos=B+14 := by
  cases t with
  | zero => rw [run_zero] at hx;have := r.west;omega
  | succ t =>
    have hm : (run s (t+1)).pos = move (run s t).pos .south := by rw [←hd];rfl
    refine ⟨t,rfl,?_,?_⟩
    · rw [hm];rfl
    rw [hm] at hh
    simp only [move,weight] at hh ⊢
    omega

private theorem vertical (r : Rim s D B) (hh : weight (run s t).pos=B+13) :
    (run s t).dir=.north ∨ (run s t).dir=.south := by
  have hp := r.axis.trans (axisParity_run s t).symm
  unfold axisParity at hp
  rw [hh] at hp
  cases hd : (run s t).dir <;> rw [hd] at hp <;>
    simp [Direction.horizontal] at hp ⊢ <;> omega

theorem Rim.down (r : Rim s D B) (hx : D ≤ (run s t).pos.1)
    (hh : weight (run s t).pos=B+13) (hd : (run s t).dir=.south) :
    (run s t).board (run s t).pos=false := by
  cases hc : (run s t).board (run s t).pos
  · rfl
  have hm : (run s (t+1)).pos=move (run s t).pos .east := by
    change move _ (turn ((run s t).board (run s t).pos) (run s t).dir) = _
    rw [hc,hd];rfl
  have hx' : D ≤ (run s (t+1)).pos.1 := by rw [hm];simp only [move];omega
  have hh' : weight (run s (t+1)).pos=B+14 := by
    rw [hm];simp only [weight,move] at hh ⊢;omega
  obtain ⟨j,hjt,hp,first⟩ := least_witness (fun u => (run s u).pos=(run s t).pos) t rfl
  have hj : j < t := by
    by_cases he : j=t
    · subst j
      rw [Oblique.Tilt.untouched first,r.fresh _ (by omega)] at hc
      contradiction
    omega
  have hjx : D ≤ (run s j).pos.1 := by rw [hp];exact hx
  have hjh : weight (run s j).pos=B+13 := by rw [hp];exact hh
  rcases vertical r hjh with h|h
  · have hwhite : (run s j).board (run s j).pos=false := by
      rw [hp,Oblique.Tilt.untouched first,r.fresh _ (by omega)]
    have hsame : (run s (j+1)).pos=(run s (t+1)).pos := by
      rw [hm]
      change move _ (turn ((run s j).board (run s j).pos) (run s j).dir) = _
      rw [hwhite,h,hp];rfl
    have := r.unique hx' hh' hsame
    omega
  · obtain ⟨i,hi,xi,yi⟩ := r.above hx hh hd
    obtain ⟨k,hk,xk,yk⟩ := r.above hjx hjh h
    rw [hp] at xk
    have hsame : (run s k).pos=(run s i).pos := by
      unfold weight at yi yk
      apply Prod.ext <;> omega
    have := r.unique (by omega) yi hsame
    omega

theorem Rim.up (r : Rim s D B) (hx : (run s t).pos.1=D+1)
    (hh : weight (run s t).pos=B+13) (hd : (run s t).dir=.north) :
    (run s t).board (run s t).pos=true := by
  cases hc : (run s t).board (run s t).pos
  · have hm : (run s (t+1)).pos=move (run s t).pos .east := by
      change move _ (turn ((run s t).board (run s t).pos) (run s t).dir) = _
      rw [hc,hd];rfl
    have := r.roof (t+1) (by rw [hm];simp only [move];omega)
    rw [hm] at this
    simp only [move,weight] at this hh
    omega
  rfl

/-- Once the vent has been used, 14 cannot recur and all subsequent
reads of 13 would need to be black, starting on a white cell. -/
theorem Rim.seal (r : Rim s D B) (hx : (run s t).pos.1=D+1)
    (hh : weight (run s t).pos=B+13) (hd : (run s t).dir=.north) :
    Sealed s D B (t+1) := by
  have hc := r.up hx hh hd
  obtain ⟨j,hjt,hp,first⟩ := least_witness (fun u => (run s u).pos=(run s t).pos) t rfl
  have hj : j < t := by
    by_cases he : j=t
    · subst j
      rw [Oblique.Tilt.untouched first,r.fresh _ (by omega)] at hc
      contradiction
    omega
  have hjx : (run s j).pos.1=D+1 := by rw [hp];exact hx
  have hjh : weight (run s j).pos=B+13 := by rw [hp];exact hh
  have hdown : (run s j).dir=.south := by
    rcases vertical r hjh with h|h
    · have hblack := r.up hjx hjh h
      rw [hp,Oblique.Tilt.untouched first,r.fresh _ (by omega)] at hblack
      contradiction
    exact h
  obtain ⟨i,hi,xi,yi⟩ := r.above (by omega) hjh hdown
  have unique (u : Nat) (xu : (run s u).pos.1=D+1) (yu : weight (run s u).pos=B+14) : i=u := by
    apply r.unique (by omega) yi
    unfold weight at yu yi
    apply Prod.ext <;> omega
  have white : (run s (t+1)).board (run s t).pos=false := by
    change flip _ _ _ = false
    simp [flip,hc]
  intro l hl xl
  by_cases he : D+2 ≤ (run s l).pos.1
  · exact r.roof l he
  have cap := r.cap l (by omega)
  by_cases h₁ : weight (run s l).pos=B+14
  · have := unique l (by omega) h₁
    omega
  by_cases h₂ : weight (run s l).pos=B+13
  · have same : (run s l).pos=(run s t).pos := by
      unfold weight at hh h₂
      apply Prod.ext <;> omega
    have black (u : Nat) (_ : u < l+1) (hu : (run (run s (t+1)) u).pos=(run s t).pos) :
        (run (run s (t+1)) u).board (run s t).pos=true := by
      rw [←run_add] at hu ⊢
      have xu : (run s (t+1+u)).pos.1=D+1 := by rw [hu];exact hx
      have yu : weight (run s (t+1+u)).pos=B+13 := by rw [hu];exact hh
      rcases vertical r yu with h|h
      · rw [←hu]; exact r.up xu yu h
      · obtain ⟨v,hv,xv,yv⟩ := r.above (by omega) yu h
        have := unique v (by omega) yv
        omega
    rcases TraceHull.fixed_read _ _ _ _ black with h|h
    · have hu := h (l-(t+1)) (by omega)
      rw [←run_add,show t+1+(l-(t+1))=l by omega] at hu
      contradiction
    rw [white] at h
    exact (Bool.false_ne_true h.1).elim
  omega

#print axioms Rim.seal
#print axioms Rim.down
end LangtonsAnt.Twelve.Energy.Vent
