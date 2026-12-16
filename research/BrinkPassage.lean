import BrinkColumn

namespace LangtonsAnt.Twelve.Energy.Brink
open Sloped DiagonalStrip

theorem valid {upper : Bool} {r t : Item} {a k d : Nat} {e : Int}
    (hc : accept upper k r t e d = true) (he : (r.l.east e).testBit a = true)
    (hg : d = 15 → gate r.z e.toNat = true) :
    launch upper r.q k r.z e ≠ .timeout ∧ ∀ u y, launch upper r.q k r.z e = .west u y →
      t.q + d ≤ r.q ∧
        ((d = 0 ∧ u = t.z ∧ transfer (r.l.east e) t y .west = true) ∨
         (0 < d ∧ Fits t (dropped d y) (u >>> (13*(d-1))))) := by
  have hn : r.l.east e ≠ 0 := by intro h; simp [h] at he
  simp only [accept,hn,↓reduceIte] at hc
  by_cases hd : d=15
  · simp [hd,hg hd] at hc
  rw [ite_eq_right hd] at hc
  constructor
  · intro h;rw [h] at hc;contradiction
  intro u y h
  rw [h] at hc
  obtain ⟨hq,hs⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨of_decide_eq_true hq,?_⟩
  by_cases h₀ : d = 0
  · left
    exact ⟨h₀,by simpa only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq] using hs⟩
  · right
    exact ⟨by omega,by simpa only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Fits] using hs⟩

variable {s : State} {upper : Bool} {X B : Int} {q t n k i : Nat}
  {rows : Nat → Item} {target : Hints}

/-- Projected returns advance the cut, paying the displacement from q.
It is sufficient to track the ribbon to the current time at the current
cut. Neither the original energy cap nor a time limit is needed. -/
structure At (upper : Bool) (s : State) (X B : Int) (rows : Nat → Item) (n i t : Nat) : Prop where
  index : i < n
  frame : Frame s X B t
  region : Boundary upper s X B (rows i).q
  location : Here s X B (rows i) t

/-- Only the east port actually reached needs a conventional handler.
A stronger checker may exclude the other ports by a separate replay. -/
structure Guide (upper : Bool) (s : State) (D B : Int) (n k : Nat)
    (rows : Nat → Item) (target : Hints) : Prop where
  left : ∀ i, i<n → 0 < (rows i).q ∧ leftCheck (rows i) = true
  right : ∀ {X i t a}, D ≤ X → At upper s X B rows n i t →
    AtRight s X B ⟨(rows i).z,(rows i).l⟩ t a →
    let e := weight (run s t).pos-B
    target i e / 16 < n ∧
      accept upper k (rows i) (rows (target i e / 16)) e (target i e % 16) = true

theorem Closed.guide {D : Int} (hr : Closed upper n k rows target) :
    Guide upper s D B n k rows target :=
  ⟨fun _ hi => (hr.row hi).1,fun _ h act => (hr.row h.index).2 _ (Lanes.east_mem act.bit)⟩

theorem At.advance {D : Int} (h : At upper s X B rows n i t)
    (hr : Guide upper s D B n k rows target) (hD : D ≤ X)
    (hn : ¬∃ j, Subband.Embedded 13 B (run s j)) :
    ∃ Y j v, t < v ∧ D ≤ Y ∧ Y+(rows j).q ≤ X+(rows i).q ∧ At upper s Y B rows n j v := by
  have f := h.frame
  have g := h.region
  obtain ⟨hq,hl⟩ := hr.left _ h.index
  obtain ⟨a,act | west⟩ := h.location
  case inr =>
    obtain ⟨v,hv,f',h'⟩ := west.advance g hq f hl
    exact ⟨X,i,v,hv,hD,Int.le_refl _,h.index,f',g,h'⟩
  have hp := Lanes.east_mem act.bit
  have hg := (f.later (show X ≤ X+1 by omega)).gate (Nat.le_refl _) act.dir act.xpos hp act.tape
  obtain ⟨hj,hc⟩ := hr.right hD h act
  let e := weight (run s t).pos-B
  let j := target i e / 16
  let d := target i e % 16
  change j < n at hj
  change accept upper k (rows i) (rows j) e d = true at hc
  have he := launch_sound g f.guard act.xpos act.dir act.col act.tape k
  change Witness s X B a t (launch upper (rows i).q k (rows i).z e) at he
  obtain ⟨hno,hw⟩ := valid hc act.bit (fun _ => hg)
  cases ho : launch upper (rows i).q k (rows i).z e with
  | timeout => exact (hno ho).elim
  | wall => rw [ho] at he; exact False.elim he
  | seed => rw [ho] at he; exact (hn he).elim
  | west z y =>
    rw [ho] at he
    obtain ⟨v,hv,guard,hx,hd,hy,hcol,hz⟩ := he
    have htv : t < v := by
      have := act.xpos
      by_cases heq : t=v
      · subst v;omega
      omega
    have f' : Frame s X B v := ⟨f.west,f.fresh,f.axis,guard⟩
    obtain ⟨hpays,hret⟩ := hw z y ho
    have hq' := (hr.left _ hj).1
    rcases hret with ⟨h₀,hz',htr⟩ | ⟨hd',hf⟩
    · subst z
      rw [←hy,←hd] at htr
      have g' := g.later (Int.le_refl _) (q':=(rows j).q) (by omega)
      obtain ⟨f'',h'⟩ := across g' hq' f' act.small act.bit hcol hz hx (by rw [hd];rfl) htr
      exact ⟨X,j,v+2,by omega,hD,by omega,hj,f'',g',h'⟩
    · rw [←hy] at hf
      have hm := hz.shift (show X+1 ≤ X+(d:Int) by omega)
      rw [show (X+(d:Int)-(X+1)).toNat=d-1 by omega] at hm
      obtain ⟨hc,hz⟩ := Tape.splitColumn hm
      rw [hf.1] at hz
      refine ⟨X+d,j,v,htv,by omega,by omega,hj,f'.later (by omega),g.later (by omega) (by omega),?_⟩
      exact ⟨_,Or.inr ⟨Nat.mod_lt _ (by decide),hc,hz,.inl (by omega),_,
        f'.project (Nat.le_refl _) hd' hx hd,hf.2⟩⟩

theorem At.progress (h : At upper s X B rows n i t) (hr : Closed upper n k rows target)
    (hn : ¬∃ j, Subband.Embedded 13 B (run s j)) :
    ∃ Y j v, t < v ∧ Y+(rows j).q ≤ X+(rows i).q ∧ At upper s Y B rows n j v := by
  obtain ⟨Y,j,v,hv,_,hh,h'⟩ := h.advance hr.guide (Int.le_refl _) hn
  exact ⟨Y,j,v,hv,hh,h'⟩

theorem Guide.embedded (hr : Guide upper s X B n k rows target)
    (hn : 0 < n) (hz : (rows 0).z=0) (hw : (rows 0).top.testBit 0=true)
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s) (g : Boundary upper s X B (rows 0).q)
    (he : EscapesEast s) : ∃ j, Subband.Embedded 13 B (run s j) := by
  apply Classical.byContradiction
  intro hno
  have f : Frame s X B 0 := by
    refine ⟨hwest,fresh,axis,?_⟩
    intro i hi hx
    rw [show i=0 by omega,run_zero] at hx ⊢
    exact ⟨g.low 0 hx (.inr (by rw [run_zero];omega)) (fun _ hj => by omega),fun hl => by omega⟩
  have h : At upper s X B rows n 0 0 := by
    refine ⟨hn,f,g,0,Or.inr ⟨by decide,?_,?_,.inl (by rw [run_zero];omega),.top,f.start,hw⟩⟩
    · intro p hx _ _
      rw [run_zero,fresh p (by omega)]
      simp
    · intro p hx _ _
      rw [run_zero,fresh p (by omega),hz]
      simp
  have late (N : Nat) : ∃ Y j v, N ≤ v ∧ X ≤ Y ∧ Y+(rows j).q ≤ X+(rows 0).q ∧
      At upper s Y B rows n j v := by
    induction N with
    | zero => exact ⟨X,0,0,by decide,Int.le_refl _,Int.le_refl _,h⟩
    | succ N ih =>
      obtain ⟨Y,j,v,hv,hD,hl,ha⟩ := ih
      obtain ⟨Z,l,w,hw,hD',hz,h'⟩ := ha.advance hr hD hno
      exact ⟨Z,l,w,by omega,hD',by omega,h'⟩
  obtain ⟨N,hN⟩ := he (X+(rows 0).q)
  obtain ⟨Y,j,v,hv,_,hl,ha⟩ := late N
  have hx := ha.location.bound
  have hq := (hr.left _ ha.index).1
  have := hN _ hv
  omega

theorem Closed.embedded (hr : Closed upper n k rows target)
    (hn : 0 < n) (hz : (rows 0).z=0) (hw : (rows 0).top.testBit 0=true)
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s) (g : Boundary upper s X B (rows 0).q)
    (he : EscapesEast s) : ∃ j, Subband.Embedded 13 B (run s j) := by
  exact hr.guide.embedded hn hz hw hwest fresh axis g he

#print axioms At.progress
#print axioms Closed.embedded
end LangtonsAnt.Twelve.Energy.Brink
