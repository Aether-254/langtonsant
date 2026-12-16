import LedgeColumn
import BrinkPassage

namespace LangtonsAnt.Twelve.Energy.Ledge
open Sloped DiagonalStrip
open Brink (Trail)

variable {s : State} {A X B : Int} {q t n k i : Nat} {r : Item}
  {rows : Nat → Item} {target : Hints}

/-- Only the *destination* needs a complete western triangle. -/
private theorem projected {d : Nat} (h : Frame s (X+d) B t)
    (hd : 0 < d) (hx : (run s t).pos.1=X) (hw : (run s t).dir=.west) :
    Flag (dropped d (weight (run s t).pos-B)) (X+d) B (run s t) := by
  rw [dropped]
  split
  next => exact h.arrive (Nat.le_refl _) (by omega) hw
  split
  next he =>
    right
    obtain ⟨m,hm,ht,hl⟩ := Sloped.admissible_local h.west h.fresh h.axis h.guard
    have ho : inside (localPt (X+d) B (run s t).pos) = false := by
      apply decide_eq_false
      unfold weight at he
      simp only [localPt];omega
    have h₀ : (localPt (X+d) B (run s t).pos).1 ≠ 0 := by simp [localPt];omega
    have h₂ : localPt (X+d) B (run s t).pos ≠ (0,2) :=
      fun he => h₀ (congrArg Prod.fst he)
    have h₄ : localPt (X+d) B (run s t).pos ≠ (0,4) :=
      fun he => h₀ (congrArg Prod.fst he)
    refine ⟨m,hm,ht,?_⟩
    simp only [Western.Table.permit,ho,h₂,h₄]
    exact outer_permits ho hl
  exact Or.inl rfl

structure At (s : State) (A X B : Int) (rows : Nat → Item) (n i t : Nat) : Prop where
  index : i < n
  region : Zone s A X B (unpack (rows i)).q
  paid : A+phase (rows i) ≤ X-3
  history : Trail A s X B t
  location : Here s X B (rows i) t

theorem At.progress (h : At s A X B rows n i t) (hr : Closed n k rows target)
    (hn : ¬∃ j, Subband.Embedded 13 B (run s j)) :
    ∃ Y j v, t < v ∧ Y+(unpack (rows j)).q ≤ X+(unpack (rows i)).q ∧ At s A Y B rows n j v := by
  have f := h.history
  have g := h.region
  have hpay := h.paid
  obtain ⟨⟨hq,hl⟩,handlers⟩ := hr.row h.index
  obtain ⟨a,act | west⟩ := h.location
  case inr =>
    obtain ⟨v,hv,f',h'⟩ := west.advance g hq f hpay hl
    exact ⟨X,i,v,hv,Int.le_refl _,h.index,g,hpay,f',h'⟩
  have hp := Lanes.east_mem act.bit
  obtain ⟨hj,hc⟩ := handlers _ hp
  let e := weight (run s t).pos-B
  let j := target i e / 16
  let d := target i e % 16
  change j < n at hj
  change accept k (rows i) (rows j) e d = true at hc
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hphase,hgate⟩,hack⟩ := hc
  have hg (hd : d=15) : gate (unpack (rows i)).z e.toNat = true := by
    have := hgate hd
    exact (g.frame f (show X ≤ X+1 by omega) (by omega)).gate
      (Nat.le_refl _) act.dir act.xpos hp act.tape
  have he : Brink.Trace A s X B a t (Brink.launch true (unpack (rows i)).q k (rows i).z e) := by
    have hx := act.xpos
    have ht := f _ (Nat.le_refl _) (by omega)
    have := ht.2 (by omega)
    unfold Brink.launch
    apply Brink.roll_sound (by omega) g.contact (fun i hi => f i (by omega))
    exact ⟨act.col,act.tape,by omega,by unfold e; omega,act.dir,by decide⟩
  obtain ⟨hno,hw⟩ := Brink.valid hack act.bit hg
  cases ho : Brink.launch true (unpack (rows i)).q k (rows i).z e with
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
    obtain ⟨hpays,hret⟩ := hw z y ho
    have hq' := (hr.row hj).1.1
    rcases hret with ⟨h₀,hz',htr⟩ | ⟨hd',hf⟩
    · change z = (rows j).z at hz'
      subst z
      change transfer ((rows i).l.east e) (rows j) y .west = true at htr
      rw [←hy,←hd] at htr
      have g' := g.later (Int.le_refl _) (q':=(unpack (rows j)).q) (by omega)
      have hpay' : A+phase (rows j) ≤ X-3 := by omega
      obtain ⟨f',h'⟩ := across g' hq' guard hpay' act.small act.bit hcol hz hx (by rw [hd];rfl) htr
      exact ⟨X,j,v+2,by omega,by omega,hj,g',hpay',f',h'⟩
    · rw [←hy] at hf
      have hm := hz.shift (show X+1 ≤ X+(d:Int) by omega)
      rw [show (X+(d:Int)-(X+1)).toNat=d-1 by omega] at hm
      obtain ⟨hc,hz⟩ := Tape.splitColumn hm
      rw [hf.1] at hz
      refine ⟨X+d,j,v,htv,by omega,hj,g.later (by omega) (by omega),by omega,?_,?_⟩
      · exact fun u hu hy => ⟨g.low u hy,fun hu' => (guard u hu hy).2 (by omega)⟩
      · refine ⟨_,Or.inr ⟨Nat.mod_lt _ (by decide),hc,hz,.inl (by omega),
          dropped d (weight (run s v).pos-B),?_,hf.2⟩⟩
        intro hready
        exact projected (g.frame guard (by omega) (by omega)) hd' hx hd

theorem Closed.embedded (hr : Closed n k rows target)
    (hn : 0 < n) (hp : phase (rows 0) = 0) (hz : (rows 0).z=0)
    (hw : (rows 0).top.testBit 0=true)
    (g : Zone s (X-3) X B (unpack (rows 0)).q)
    (he : EscapesEast s) : ∃ j, Subband.Embedded 13 B (run s j) := by
  apply Classical.byContradiction
  intro hno
  have hw' := g.west
  have h : At s (X-3) X B rows n 0 0 := by
    refine ⟨hn,g,by omega,?_,0,Or.inr ⟨by decide,?_,?_,.inl (by rw [run_zero];omega),
      .top,by omega,hw⟩⟩
    · intro i hi hx
      rw [show i=0 by omega,run_zero] at hx
      omega
    · intro p hx _ _
      rw [run_zero,g.fresh p (by omega)]
      simp
    · intro p hx _ _
      rw [run_zero,g.fresh p (by omega),hz]
      simp
  have late (N : Nat) : ∃ Y j v, N ≤ v ∧ Y+(unpack (rows j)).q ≤ X+(unpack (rows 0)).q ∧
      At s (X-3) Y B rows n j v := by
    induction N with
    | zero => exact ⟨X,0,0,by decide,Int.le_refl _,h⟩
    | succ N ih =>
      obtain ⟨Y,j,v,hv,hl,ha⟩ := ih
      obtain ⟨Z,l,w,hw,hz,h'⟩ := ha.progress hr hno
      exact ⟨Z,l,w,by omega,by omega,h'⟩
  obtain ⟨N,hN⟩ := he (X+(unpack (rows 0)).q)
  obtain ⟨Y,j,v,hv,hl,ha⟩ := late N
  have hx := ha.location.bound
  have hq := (hr.row ha.index).1.1
  have := hN _ hv
  omega

#print axioms At.progress
#print axioms Closed.embedded
end LangtonsAnt.Twelve.Energy.Ledge
