import CoveColumn

namespace LangtonsAnt.Twelve.Energy.Cove
open Sill DiagonalStrip

theorem valid {r t : Item} {a k d : Nat} {e : Int}
    (hc : accept k r t e d = true) (he : (r.l.east e).testBit a = true)
    (hg : d = 15 → gate r.z e.toNat = true) (hr : Arc.retry false r e ≠ true) :
    Brink.launch false r.q k r.z e ≠ .timeout ∧
      ∀ u y, Brink.launch false r.q k r.z e = .west u y → t.q + d = r.q ∧
        ((d = 0 ∧ u = t.z ∧ transfer (r.l.east e) t y .west = true ∧
          Extra t (r.l.east e) y .west) ∨
         (0 < d ∧ Fits t (dropped d y) (u >>> (13*(d-1))))) := by
  have hn : r.l.east e ≠ 0 := by intro h; simp [h] at he
  simp only [accept,hn,↓reduceIte] at hc
  by_cases hd : d=15
  · simp [hd,hg hd] at hc
  rw [ite_eq_right hd] at hc
  constructor
  · intro h
    rw [h] at hc
    exact hr hc
  intro u y h
  rw [h] at hc
  obtain ⟨hq,hs⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨of_decide_eq_true hq,?_⟩
  by_cases h₀ : d = 0
  · simp only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hs
    refine .inl ⟨h₀,hs.1.1,hs.1.2,?_⟩
    intro hq' hy
    have h := hs.2
    simp only [hq',hy,bne_self_eq_false,Bool.false_or] at h
    exact h
  · right
    exact ⟨by omega,by simpa only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Fits] using hs⟩

variable {s : State} {X B : Int} {t n k i : Nat} {rows : Nat → Item} {target : Hints}

structure At (s : State) (X B : Int) (rows : Nat → Item) (n i t : Nat) : Prop where
  index : i < n
  frame : Frame s X B t
  region : Zone s X B (rows i).q
  location : Here s X B (rows i) t

theorem At.progress (h : At s X B rows n i t) (hr : Closed n k rows target)
    (hn : ¬∃ j, Subband.Embedded 13 B (run s j)) :
    ∃ Y j v, t < v ∧ Y+(rows j).q = X+(rows i).q ∧ At s Y B rows n j v := by
  have f := h.frame
  have g := h.region
  obtain ⟨⟨_,hl⟩,handlers⟩ := hr.row h.index
  obtain ⟨a,act | west⟩ := h.location
  case inr =>
    obtain ⟨v,hv,f',h'⟩ := west.advance g f hl
    exact ⟨X,i,v,hv,rfl,h.index,f',g,h'⟩
  have hp := Lanes.east_mem act.bit
  have hg := (f.later (show X ≤ X+1 by omega)).gate (Nat.le_refl _) act.dir act.xpos hp act.tape
  obtain ⟨hj,hc⟩ := handlers _ hp
  let e := weight (run s t).pos-B
  let j := target i e / 16
  let d := target i e % 16
  change j < n at hj
  change accept k (rows i) (rows j) e d = true at hc
  have he := g.launch f act.xpos act.dir act.col act.tape k
  change Brink.TraceAt (X-5) (X+9) s X B a t (Brink.launch false (rows i).q k (rows i).z e) at he
  obtain ⟨hno,hw⟩ := valid hc act.bit (fun _ => hg) (g.no_retry f act.xpos act.dir act.tape)
  cases ho : Brink.launch false (rows i).q k (rows i).z e with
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
    have hq' := (hr.row hj).1.1.1
    rcases hret with ⟨h₀,hz',htr,extra⟩ | ⟨hd',hf⟩
    · subst z
      rw [←hy,←hd] at htr extra
      have g' := g.later (Int.le_refl _) hq' (by omega)
      have hu := g.return_bound f.west hx hd
      obtain ⟨f'',h'⟩ := across g' f' act.small act.bit hcol hz hx (by rw [hd];rfl)
        (by omega) htr extra
      exact ⟨X,j,v+2,by omega,by omega,hj,f'',g',h'⟩
    · rw [←hy] at hf
      have hm := hz.shift (show X+1 ≤ X+(d:Int) by omega)
      rw [show (X+(d:Int)-(X+1)).toNat=d-1 by omega] at hm
      obtain ⟨hc,hz⟩ := Tape.splitColumn hm
      rw [hf.1] at hz
      refine ⟨X+d,j,v,htv,by omega,hj,f'.later (by omega),g.later (by omega) hq' (by omega),?_⟩
      exact ⟨_,Or.inr ⟨Nat.mod_lt _ (by decide),hc,hz,.inl (by omega),_,
        f'.project (Nat.le_refl _) hd' hx hd,hf.2⟩⟩

theorem Closed.embedded (hr : Closed n k rows target)
    (hn : 0 < n) (hz : (rows 0).z=0) (hw : (rows 0).top.testBit 0=true)
    (hwest : s.pos.1 < X-5) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s) (g : Zone s X B (rows 0).q)
    (he : EscapesEast s) : ∃ j, Subband.Embedded 13 B (run s j) := by
  apply Classical.byContradiction
  intro hno
  have f : Frame s X B 0 := by
    refine ⟨by omega,fresh,axis,?_⟩
    intro i hi hx
    rw [show i=0 by omega,run_zero] at hx
    omega
  have h : At s X B rows n 0 0 := by
    refine ⟨hn,f,g,0,Or.inr ⟨by decide,?_,?_,.inl (by rw [run_zero];omega),.top,f.start,hw⟩⟩
    · intro p hx _ _
      rw [run_zero,fresh p (by omega)]
      simp
    · intro p hx _ _
      rw [run_zero,fresh p (by omega),hz]
      simp
  have late (N : Nat) : ∃ Y j v, N ≤ v ∧ Y+(rows j).q = X+(rows 0).q ∧
      At s Y B rows n j v := by
    induction N with
    | zero => exact ⟨X,0,0,by decide,rfl,h⟩
    | succ N ih =>
      obtain ⟨Y,j,v,hv,hl,ha⟩ := ih
      obtain ⟨Z,l,w,hw,hz,h'⟩ := ha.progress hr hno
      exact ⟨Z,l,w,by omega,by omega,h'⟩
  obtain ⟨N,hN⟩ := he (X+(rows 0).q)
  obtain ⟨Y,j,v,hv,hl,ha⟩ := late N
  have hx := ha.location.bound
  have hq := ha.region.pos
  have := hN _ hv
  omega

#print axioms At.progress
#print axioms Closed.embedded
end LangtonsAnt.Twelve.Energy.Cove
