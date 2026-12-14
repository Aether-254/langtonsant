import MeridianCap

/-!
# A forced four-step loop at a tilted extreme

The two sites north and east of a shoulder are single-use. A second,
black, southward passage through that shoulder would either use its
northern predecessor for the second time or enter its eastern successor
for the second time. Thus the shoulder turns on either side of a
sufficiently high exposed vertex are white as well.
-/
namespace LangtonsAnt.Oblique.Meridian

variable {s : State} {i j t : Nat} {a b : Nat} {U : Int} {p q : Point}

def Clear (s : State) (p : Point) : Prop :=
  ∀ q : Point, p.1 - 1 ≤ q.1 → q.1 ≤ p.1 + 1 → Fresh s q

def Rim (a b : Nat) (U : Int) (p : Point) : Prop :=
  U + (max a b : Nat) < linear a b p + 2 * (min a b : Nat)

theorem Rim.top (hr : Rim a b U p) : Top a b U p := by
  unfold Rim at hr
  unfold Top
  omega

theorem Rim.nw (hr : Rim a b U p) : Top a b U (move (move p .west) .north) := by
  unfold Rim at hr
  simp only [Top,lin_north,lin_west]
  omega

theorem Rim.se (hr : Rim a b U p) : Top a b U (move (move p .south) .east) := by
  unfold Rim at hr
  simp only [Top,lin_east,lin_south]
  omega

theorem south_before (h₀ : s.pos≠q) (ht : (run s t).pos=q)
    (hd : (run s t).dir=.south) :
    ∃ j, t=j+1 ∧ (run s j).pos=move q .north := by
  cases t with
  | zero => exact (h₀ ht).elim
  | succ j =>
    refine ⟨j,rfl,?_⟩
    rw [arrive,hd] at ht
    rw [← ht]
    simp [move]

theorem south_white (h : Capped s a b U) (hf : Fresh s q)
    (ht : (run s t).pos=q) (hd : (run s t).dir=.south)
    (hn : Top a b U (move q .north)) (hfn : Fresh s (move q .north))
    (he : Top a b U (move q .east)) (hfe : Fresh s (move q .east)) :
    readColor s t=false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  have hb' : (run s t).board q≠false := by
    unfold readColor at hb
    rw [ht] at hb
    rw [hb]
    decide
  obtain ⟨i,hlt,hi,hw⟩ := before hb' hf.2
  have hs := same_cell_same_axis s (hi.trans ht.symm)
  rw [hd] at hs
  cases hd' : (run s i).dir with
  | east | west => rw [hd'] at hs;contradiction
  | north =>
    have h₁ : (run s (i+1)).pos=move q .east := by
      rw [arrive,depart,hi,hw,hd'];rfl
    have h₂ : (run s (t+1)).pos=move q .east := by
      rw [arrive,depart,ht,hb,hd];rfl
    have := he.once h hfe h₁ h₂
    omega
  | south =>
    obtain ⟨u,hu,hpu⟩ := south_before hf.1 hi hd'
    obtain ⟨v,hv,hpv⟩ := south_before hf.1 ht hd
    have := hn.once h hfn hpu hpv
    omega

theorem east_before (h₀ : s.pos≠p) (ht : (run s t).pos=p)
    (hd : (run s t).dir=.east) :
    ∃ j, t=j+1 ∧ (run s j).pos=move p .west := by
  cases t with
  | zero => exact (h₀ ht).elim
  | succ j =>
    refine ⟨j,rfl,?_⟩
    rw [arrive,hd] at ht
    rw [← ht]
    simp [move]

theorem Rim.approach (hr : Rim a b U p) (h : Capped s a b U) (hf : Clear s p)
    (hl : (run s t).pos=move p .west)
    (hd : (run s (t+1)).dir=.east) :
    (run s t).dir=.north ∧ readColor s t=false := by
  have hp := hr.top
  have hq : Top a b U (move (move p .west) .east) := by
    simpa [move] using hp
  rw [depart] at hd
  cases hc : (run s t).dir <;> cases hb : readColor s t <;> rw [hc,hb] at hd <;>
    first | exact ⟨rfl,rfl⟩ | contradiction | skip
  have hw := south_white h (hf _ (by simp only [move];omega) (by simp only [move];omega))
    hl hc hr.nw (hf _ (by simp only [move];omega) (by simp only [move];omega))
    hq (hf _ (by simp only [move];omega) (by simp only [move];omega))
  rw [hw] at hb
  contradiction

theorem Rim.leave (hr : Rim a b U p) (h : Capped s a b U) (hf : Clear s p)
    (hs : (run s t).pos=move p .south) (hd : (run s t).dir=.south) :
    readColor s t=false := by
  have hq : Top a b U (move (move p .south) .north) := by simpa [move] using hr.top
  exact south_white h (hf _ (by simp only [move];omega) (by simp only [move];omega))
    hs hd hq (hf _ (by simp only [move];omega) (by simp only [move];omega))
    hr.se (hf _ (by simp only [move];omega) (by simp only [move];omega))

#print axioms south_white
#print axioms Rim.approach
#print axioms Rim.leave
end LangtonsAnt.Oblique.Meridian

namespace LangtonsAnt.Oblique.Meridian

variable {s : State} {i t : Nat} {a b : Nat} {U : Int} {p : Point}

/-- Three white turns centred at time t give a simple four-step tour
of a unit square, with the colour at the repeated vertex reversed. -/
structure Loop (s : State) (t : Nat) (d : Direction) : Prop where
  delay : 2 ≤ t
  approach : (run s (t-1)).dir=d.left
  enter : (run s t).dir=d
  leave : (run s (t+1)).dir=d.right
  exit : (run s (t+2)).dir=d.right.right
  pre : readColor s (t-1)=false
  atSite : readColor s t=false
  post : readColor s (t+1)=false
  closed : (run s (t+2)).pos=(run s (t-2)).pos
  toggled : readColor s (t+2) = !readColor s (t-2)

private theorem square {d : Direction}
    (h₁ : (run s (i+1)).dir=d.left) (h₂ : (run s (i+2)).dir=d)
    (h₃ : (run s (i+3)).dir=d.right) (h₄ : (run s (i+4)).dir=d.right.right) :
    (run s (i+4)).pos=(run s i).pos ∧
    readColor s (i+4) = !readColor s i := by
  have h₁' : (run s (i+1)).pos=move (run s i).pos d.left := by rw [arrive,h₁]
  have h₂' : (run s (i+2)).pos=move (move (run s i).pos d.left) d := by
    rw [arrive s (i+1),h₁',h₂]
  have h₃' : (run s (i+3)).pos=move (move (move (run s i).pos d.left) d) d.right := by
    rw [arrive s (i+2),h₂',h₃]
  have h₄' : (run s (i+4)).pos=(run s i).pos := by
    rw [arrive s (i+3),h₃',h₄]
    cases d <;> apply Prod.ext <;> simp only [Direction.left,Direction.right,move] <;> omega
  have hn₁ : (run s i).pos ≠ (run s (i+1)).pos := by
    rw [h₁']
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    cases d <;> simp only [Direction.left,move] at hx hy <;> omega
  have hn₂ : (run s i).pos ≠ (run s (i+2)).pos := by
    rw [h₂']
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    cases d <;> simp only [Direction.left,move] at hx hy <;> omega
  have hn₃ : (run s i).pos ≠ (run s (i+3)).pos := by
    rw [h₃']
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    cases d <;> simp only [Direction.left,Direction.right,move] at hx hy <;> omega
  refine ⟨h₄',?_⟩
  unfold readColor
  rw [h₄']
  change flip _ (run s (i+3)).pos (run s i).pos=_
  rw [flip_other _ hn₃]
  change flip _ (run s (i+2)).pos (run s i).pos=_
  rw [flip_other _ hn₂]
  change flip _ (run s (i+1)).pos (run s i).pos=_
  rw [flip_other _ hn₁]
  exact flip_same _ _

theorem Loop.of_triple {d : Direction} (ht : 2≤t)
    (h₁ : (run s (t-1)).dir=d.left) (h₂ : (run s t).dir=d)
    (c₁ : readColor s (t-1)=false) (c₂ : readColor s t=false)
    (c₃ : readColor s (t+1)=false) : Loop s t d := by
  have h₃ : (run s (t+1)).dir=d.right := by rw [depart,c₂,h₂];rfl
  have h₄ : (run s (t+2)).dir=d.right.right := by rw [depart s (t+1),c₃,h₃];rfl
  have hs := square (i := t-2) (d := d) (s := s)
    (by rw [show t-2+1=t-1 by omega];exact h₁)
    (by rw [show t-2+2=t by omega];exact h₂)
    (by rw [show t-2+3=t+1 by omega];exact h₃)
    (by rw [show t-2+4=t+2 by omega];exact h₄)
  rw [show t-2+4=t+2 by omega] at hs
  exact ⟨ht,h₁,h₂,h₃,h₄,c₁,c₂,c₃,hs.1,hs.2⟩

/-- The arc is obligatory at every site in the top 2 min − max ranks
whose three columns were initially fresh. -/
theorem Rim.loop (hr : Rim a b U p) (h : Capped s a b U) (hf : Clear s p)
    (ht : (run s t).pos=p) : Loop s t .east := by
  have h₀ := hf p (by omega) (by omega)
  obtain ⟨hd,hc⟩ := hr.top.white h h₀ ht
  obtain ⟨j,rfl,hl⟩ := east_before h₀.1 ht hd
  have hj : 0<j := by
    cases j with
    | zero => exact ((hf (move p .west) (by simp only [move];omega)
        (by simp only [move];omega)).1 hl).elim
    | succ j => omega
  obtain ⟨h₁,c₁⟩ := hr.approach h hf hl hd
  have h₃ : (run s (j+1+1)).dir=.south := by rw [depart,hd,hc];rfl
  have hs : (run s (j+1+1)).pos=move p .south := by rw [arrive,h₃,ht]
  exact Loop.of_triple (by omega) h₁ hd c₁ hc (hr.leave h hf hs h₃)

#print axioms Loop.of_triple
#print axioms Rim.loop
end LangtonsAnt.Oblique.Meridian

/-! Arbitrary finite supports and either escape direction. -/
namespace LangtonsAnt.Oblique
open DiagonalStrip

namespace Meridian
variable {s : State} {T t : Nat} {a b : Nat} {B : Int} {p : Point} {d : Direction}

theorem Clear.rotate (hf : Clear s p) :
    Clear (rotateState .south s) (rotatePoint .south p) := by
  intro q hl hu
  simp only [rotatePoint] at hl hu
  obtain ⟨hx,hb⟩ := hf (rotatePoint .south q) (by simp only [rotatePoint];omega)
    (by simp only [rotatePoint];omega)
  refine ⟨?_,hb⟩
  intro he
  apply hx
  change rotatePoint .south s.pos=q at he
  rw [←he]
  exact (rotatePoint_inverse .south s.pos).symm

theorem fresh_tail (hf : FiniteSupport s.board) (he : EscapesEast s ∨ EscapesWest s) :
    ∃ N, ∀ t, N≤t → Clear s (run s t).pos := by
  rcases he with hw | hw
  · obtain ⟨X,h₀,hx⟩ := fresh_east_cut hf
    obtain ⟨N,hN⟩ := hw X
    refine ⟨N,fun t ht q hl _ => ?_⟩
    have := hN t ht
    refine ⟨?_,hx _ (by omega)⟩
    intro h
    rw [h] at h₀
    omega
  · obtain ⟨X,h₀,hx⟩ := fresh_east_cut (finiteSupport_rotate hf .south)
    obtain ⟨N,hN⟩ := hw (-X)
    refine ⟨N,fun t ht q _ hu => ?_⟩
    have := hN t ht
    simp only [rotateState,rotatePoint] at h₀
    refine ⟨?_,?_⟩
    · intro h
      rw [h] at h₀
      omega
    have hb := hx (rotatePoint .south q) (by simp only [rotatePoint];omega)
    simp only [rotateState,rotatePoint_inverse] at hb
    exact hb

theorem Loop.lower (hl : Loop (rotateState .south s) t .east) : Loop s t .west := by
  have h₁ := hl.approach
  have h₂ := hl.enter
  have hc₁ := hl.pre
  have hc₂ := hl.atSite
  have hc₃ := hl.post
  rw [rotate_readColor] at hc₁ hc₂ hc₃
  rw [rotate_run] at h₁ h₂
  refine Loop.of_triple hl.delay ?_ ?_ hc₁ hc₂ hc₃
  · exact (rotateDir_inverse .south _).symm.trans
      (congrArg (rotateDir .south) (show rotateDir .south (run s (t-1)).dir=Direction.north from h₁))
  · exact (rotateDir_inverse .south _).symm.trans
      (congrArg (rotateDir .south) (show rotateDir .south (run s t).dir=Direction.east from h₂))

theorem Loop.shift (hl : Loop (run s T) t d) : Loop s (T+t) d := by
  have hs := hl.delay
  have hx : T+t-1=T+(t-1) := by omega
  apply Loop.of_triple (by omega)
  · rw [hx,run_add]
    exact hl.approach
  · rw [run_add]
    exact hl.enter
  · rw [hx,readColor,run_add]
    exact hl.pre
  · rw [readColor,run_add]
    exact hl.atSite
  · rw [Nat.add_assoc,readColor,run_add]
    exact hl.post

theorem bottom_loop (h : ∀ i, B≤linear a b (run s i).pos)
    (hf : Clear s (run s t).pos)
    (hb : linear a b (run s t).pos + (max a b : Nat) < B + 2*(min a b : Nat)) :
    Loop s t .west := by
  have hc : Capped (rotateState .south s) a b (-B) := by
    intro i
    have := h i
    rw [rotate_run]
    simp only [linear,rotateState,rotatePoint,Int.mul_neg] at this ⊢
    omega
  have hr : Rim a b (-B) (rotatePoint .south (run s t).pos) := by
    simp only [Rim,linear,rotatePoint,Int.mul_neg] at hb ⊢
    omega
  exact (hr.loop hc hf.rotate (by rw [rotate_run];rfl)).lower

end Meridian

open Meridian

/-- In either direction of escape, every sufficiently late visit in
the top or bottom 2 min − max ranks is the centre of a white
three-turn loop. No eventual period or width lower bound is used. -/
theorem Tube.rim_loops {s : State} {a b T W : Nat} {B : Int}
    (h : Tube s T a b B W) (ha : 0<a) (hb : 0<b) (hf : FiniteSupport s.board) :
    ∃ N, ∀ t, N≤t →
      (B+W+(max a b : Nat) < linear a b (run s t).pos + 2*(min a b : Nat) → Loop s t .east) ∧
      (linear a b (run s t).pos + (max a b : Nat) < B+2*(min a b : Nat) → Loop s t .west) := by
  obtain ⟨N,hN⟩ := fresh_tail (finiteSupport_run _ hf T) (h.normalized ha hb).escapes
  have ht : Tube (run s T) 0 a b B W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  refine ⟨T+N,fun t hi => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : T≤t)
  have hc := hN j (by omega)
  rw [run_add]
  constructor
  · intro hr
    have hr' : Rim a b (B+W) (run (run s T) j).pos := hr
    exact (hr'.loop (fun i => (ht i (Nat.zero_le _)).2) hc rfl).shift
  · intro hr
    exact (bottom_loop (fun i => (ht i (Nat.zero_le _)).1) hc hr).shift

#print axioms Tube.rim_loops
end LangtonsAnt.Oblique
