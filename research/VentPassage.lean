import VentColumn
import VentLaunch

namespace LangtonsAnt.Twelve.Energy.Vent
open Sill DiagonalStrip

theorem valid {r t : Item} {a k d : Nat} {e : Int}
    (hc : accept k r t e d = true) (he : (r.l.east e).testBit a = true)
    (hg : d = 15 → gate r.z e.toNat = true) (hr : retry r e ≠ true) :
    launch k r e ≠ .timeout ∧ ∀ u y, launch k r e = .west u y →
      (d < reach r ∧ phase t = nextPhase r e d) ∧
        ((d = 0 ∧ u = t.z ∧ transfer (r.l.east e) t y .west = true ∧
          (y = 12 → phase t=3 ∧ Cove.high (r.l.east e) t.top false=true)) ∨
         (d = 1 ∧ Fits t (dropped d y) u)) := by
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
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hq
  refine ⟨hq,?_⟩
  by_cases h₀ : d = 0
  · simp only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hs
    refine .inl ⟨h₀,hs.1.1,hs.1.2,?_⟩
    intro hy
    have h := hs.2
    simpa only [hy,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] using h
  · right
    exact ⟨by have := reach_bound r;omega,
      by simpa only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Fits] using hs⟩

theorem evolve {r v : Item} {e : Int} {d : Nat}
    (hd : d < reach r) (hp : phase v = nextPhase r e d) :
    reach v+d = reach r ∧ (spent v → spent r ∨ lob r e=true) := by
  have hl : lob r e=true → phase r=0 := by
    simp only [lob,Bool.and_eq_true,beq_iff_eq]
    exact fun h => h.1.1
  unfold nextPhase at hp
  by_cases hz : d=0
  · rw [ite_eq_left hz] at hp
    by_cases hh : lob r e=true
    · rw [ite_eq_left hh] at hp
      exact ⟨by simp [reach,hp,hl hh,hz],fun _ => .inr hh⟩
    · rw [ite_eq_right hh] at hp
      exact ⟨by simp [reach,hp,hz],fun h => .inl (by simpa only [spent,hp] using h)⟩
  · have := reach_bound r
    have hd' : d=1 := by omega
    have hr : reach r=2 := by omega
    rw [ite_eq_right hz] at hp
    rw [hr,hd']
    split at hp
    · rename_i h
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      exact ⟨by simp [reach,hp],fun _ => h.symm⟩
    · exact ⟨by simp [reach,hp],fun h => by simp [spent,hp] at h⟩

variable {s : State} {D X B : Int} {t n k i : Nat} {rows : Nat → Item} {target : Hints}

theorem At.progress (h : At s D X B rows n i t) (hr : Closed n k rows target)
    (hn : ¬∃ j, Subband.Embedded 13 B (run s j)) : Progress s D B rows n t := by
  have f := h.frame
  have g := h.region
  obtain ⟨hl,handlers⟩ := hr.row h.index
  obtain ⟨a,act | west⟩ := h.location
  case inr => exact h.west west hl
  have hp := Lanes.east_mem act.bit
  have hg := (f.later (show X ≤ X+1 by omega)).gate (Nat.le_refl _) act.dir act.xpos hp act.tape
  obtain ⟨hj,hc⟩ := handlers _ hp
  let e := weight (run s t).pos-B
  let j := target i e / 16
  let d := target i e % 16
  change j < n at hj
  change accept k (rows i) (rows j) e d = true at hc
  have hcap : weight (run s t).pos ≤ B+12 := by
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega
  have he := g.launch f act.xpos act.dir act.col act.tape hcap k
  change Trace s D X B a t (lob (rows i) e) (launch k (rows i) e) at he
  obtain ⟨hno,hw⟩ := valid hc act.bit (fun _ => hg) (g.no_retry f act.xpos act.dir act.tape)
  cases ho : launch k (rows i) e with
  | timeout => exact (hno ho).elim
  | wall => rw [ho] at he; exact False.elim he
  | seed => rw [ho] at he; exact (hn he).elim
  | west z y =>
    rw [ho] at he
    obtain ⟨v,hv,f',hx,hd,hy,hcol,hz,hseal⟩ := he
    have htv : t < v := by
      have := act.xpos
      by_cases heq : t=v
      · subst v;omega
      omega
    obtain ⟨⟨hdist,hphase⟩,hret⟩ := hw z y ho
    obtain ⟨hd',hspent⟩ := evolve hdist hphase
    have g' : Zone s D (X+d) B (rows j) v := by
      refine ⟨g.rim,by have := g.align;omega,?_⟩
      intro hv'
      rcases hspent hv' with hp'|hl'
      · exact (g.closed hp').later hv
      · exact hseal hl'
    rcases hret with ⟨h₀,hz',htr,extra⟩ | ⟨h₁,hfits⟩
    · subst z
      rw [h₀,Int.natCast_zero,Int.add_zero] at g'
      rw [←hy,←hd] at htr
      have hu := g'.west f' hx hd
      apply Progress.earlier (u:=t) (t:=v) _ hv
      refine across hj g' f' act.small act.bit hcol hz hx (by rw [hd];rfl) hu htr ?_
      intro h12 hb
      rw [hd] at hb
      obtain ⟨hph,hhigh⟩ := extra (by omega)
      exact ⟨by omega,fun _ => Cove.high_sound hhigh act.small act.bit hb,by omega⟩
    · rw [←hy] at hfits
      obtain ⟨hc,hz'⟩ := Tape.splitColumn hz
      rw [hfits.1] at hz'
      rw [h₁,Int.natCast_one] at g'
      have f'' := f'.later (show X ≤ X+1 by omega)
      have hw := f'.project (Nat.le_refl _) (show 0 < d by omega) hx hd
      rw [h₁,Int.natCast_one] at hw
      rw [h₁] at hfits
      exact ⟨X+1,j,v,htv,hj,f'',g',⟨_,Or.inr ⟨Nat.mod_lt _ (by decide),hc,hz',
        .inl (by omega),_,hw,hfits.2⟩⟩,by omega⟩

theorem Closed.embedded (hr : Closed n k rows target)
    (hn : 0 < n) (hp : (rows 0).q=0) (hz : (rows 0).z=0) (hw : (rows 0).top.testBit 0=true)
    (g : Rim s D B) (he : EscapesEast s) : ∃ j, Subband.Embedded 13 B (run s j) := by
  apply Classical.byContradiction
  intro hno
  have hwest := g.west
  have f : Frame s D B 0 := by
    refine ⟨by omega,fun p hp => g.fresh p (by omega),g.axis,?_⟩
    intro i hi hx
    rw [show i=0 by omega,run_zero] at hx
    omega
  have h : At s D D B rows n 0 0 := by
    have hph : phase (rows 0)=0 := by rw [phase,hp]
    have hg : Zone s D D B (rows 0) 0 :=
      ⟨g,by simp [reach,hph],fun h => by unfold spent at h;omega⟩
    refine ⟨hn,f,hg,⟨0,Or.inr ⟨by decide,?_,?_,.inl (by rw [run_zero];omega),
      .top,f.start,hw⟩⟩,by rw [run_zero];omega⟩
    · intro p hx _ _
      rw [run_zero,g.fresh p (by omega)]
      simp
    · intro p hx _ _
      rw [run_zero,g.fresh p (by omega),hz]
      simp
  have late (N : Nat) : ∃ X i t, N ≤ t ∧ At s D X B rows n i t := by
    induction N with
    | zero => exact ⟨D,0,0,by decide,h⟩
    | succ N ih =>
      obtain ⟨X,i,t,ht,ha⟩ := ih
      obtain ⟨Y,j,v,hv,h'⟩ := ha.progress hr hno
      exact ⟨Y,j,v,by omega,h'⟩
  obtain ⟨N,hN⟩ := he (D+2)
  obtain ⟨X,i,t,ht,ha⟩ := late N
  have := ha.region.range
  have := ha.location.bound
  have := hN t ht
  omega

#print axioms At.progress
#print axioms Closed.embedded
end LangtonsAnt.Twelve.Energy.Vent
