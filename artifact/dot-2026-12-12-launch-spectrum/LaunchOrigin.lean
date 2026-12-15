import LaunchFill

/-!
# Canonical representatives for the complete initial states

A layout determines the full seed up to translation and rotation,
even when the first translating pose lies arbitrarily far in the future.
The inverse step reconstructs every earlier bit, not only the live ones.
-/
namespace LangtonsAnt.Onset.Cost
set_option maxRecDepth 40000

theorem same_state {s r : State} (hb : s.board=r.board)
    (hp : s.pos=r.pos) (hd : s.dir=r.dir) : s=r := by
  cases s
  cases r
  simp only at hb hp hd
  rw [hb,hp,hd]

theorem back_move (p : Point) (d : Direction) :
    move (move p d) (opposite d)=p := by
  cases d <;> apply Prod.ext <;> simp [move,opposite,Direction.right] <;> omega

theorem step_back (s : State) : before (step s)=s := by
  simp only [before,step,back_move,flip_twice,flip_same,reverse_turn]

theorem run_injective {s r : State} {n : Nat} (h : run s n=run r n) : s=r := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [run_succ,run_succ] at h
    simpa only [step_back] using congrArg before h

def back (s : State) : Nat → State
  | 0 => s
  | n+1 => before (back s n)

theorem run_back (s : State) (n : Nat) : run (back s n) n=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [back,show n+1=1+n by omega,run_add]
    change run (step (before _)) n=s
    rw [undo,ih]

def origin (t g : Nat) (e : List Point) := back (decorated (103-g) e) t

variable {s : State} {t U g : Nat} {b : Caps} {v : Point} {e : List Point}

theorem direction (h : StandardHighwayFrom s U v) (j : Nat) :
    (run s (U+j)).dir=rotateDir (run s U).dir (run guide j).dir := by
  let p := (run s U).pos
  let d := (run s U).dir
  have hp : (run s U).pos=(pose d p guide).pos := by
    change p=addPoint p (rotatePoint d (0,0))
    rw [rotatePoint_zero,addPoint_zero]
  have hd : (run s U).dir=(pose d p guide).dir := (rotateDir_north d).symm
  have hr : ∀ k, readColor (run s U) k=readColor (pose d p guide) k := by
    intro k
    rw [read_after,h.2,pose,translate_readColor,rotate_readColor,guide_reads]
  have he := (run_coupling hp hd hr j).2.1
  rw [← run_add,pose_run] at he
  exact he

theorem opp_rotate (d a : Direction) : opposite (rotateDir d a)=rotateDir d (opposite a) := by
  cases d <;> cases a <;> rfl

theorem prior_dir (hp : Physical s (t+1)) (hc : Canonical s U)
    (h : StandardHighwayFrom s U v) :
    (run s t).dir=rotateDir (run s U).dir (opposite (run guide (t+104-U)).dir) := by
  have hw := canonical_here hp h
  have hh := gap hp hc
  have hn : readColor s t ≠ readColor s (t+104) := by
    intro e
    have := hp.2 t 104 (by decide) v (prior_heading hw e.symm)
    omega
  have he : readColor s t=(!readColor s (t+104)) := by
    cases a : readColor s t <;> cases c : readColor s (t+104) <;>
      first | rfl | exact (hn (a.trans c.symm)).elim
  have hd := (hw (t+1) (Nat.le_refl _)).2
  rw [show t+1+104=t+104+1 by omega] at hd
  have step_dir (n : Nat) : (run s (n+1)).dir=turn (readColor s n) (run s n).dir := rfl
  rw [step_dir (t+104),step_dir t] at hd
  have hx : (run s t).dir=opposite (run s (t+104)).dir := by
    apply unturn (readColor s t)
    rw [← hd,he,same_turn]
  rw [hx,show t+104=U+(t+104-U) by omega,direction h,opp_rotate,Nat.add_sub_cancel_left]

theorem chart_pos (s : State) (U : Nat) (v p : Point) :
    chart s U v p=addPoint (subPoint (run s U).pos v) (rotatePoint (run s U).dir p) := by
  apply Prod.ext <;> simp only [chart,addPoint,subPoint] <;> omega

theorem chart_board (s w : State) (U : Nat) (v p : Point) :
    (pose (run s U).dir (subPoint (run s U).pos v) w).board (chart s U v p)=w.board p := by
  rw [chart_pos]
  simp only [pose,translate,rotateState,subPoint_addPoint,rotatePoint_inverse]

theorem initial (hp : Physical s (t+1)) (hc : Canonical s (t+1+g))
    (hs : StandardHighwayFrom s (t+1+g) v) (hl : Layout s t g v b e) :
    s=pose (run s (t+1+g)).dir (subPoint (run s (t+1+g)).pos v) (origin t g e) := by
  apply run_injective (n:=t)
  rw [pose_run,origin,run_back]
  have hq : t+104-(t+1+g)=103-g := by omega
  apply same_state
  · funext p
    obtain ⟨q,rfl⟩ : ∃ q, chart s (t+1+g) v q=p := ⟨_,chart_onto s (t+1+g) v p⟩
    rw [chart_board]
    apply Bool.eq_iff_iff.mpr
    rw [hl.first]
    exact decide_eq_true_iff.symm
  · have hx := position hp hc hs 0
    rw [hq,Nat.add_zero,Nat.add_zero,chart_pos] at hx
    exact hx
  · have hd := prior_dir hp hc hs
    rw [hq] at hd
    exact hd

theorem produce (t : Nat) (hg : g ∈ delays) (hb : Excess g b e.length)
    (he : e.Nodup) (hs : e ⊆ slots (103-g) b.r₀ b.r₁) :
    FiniteSupport (origin t g e).board ∧ Physical (origin t g e) (t+1) ∧
      Canonical (origin t g e) (t+1+g) ∧ Both (origin t g e) t b := by
  obtain ⟨r,hr,h,hp,hc,hm⟩ := decorate t hg hb he hs
  have h' : origin t g e=r := by
    apply run_injective (n:=t)
    rw [origin,run_back,h]
  rw [h']
  exact ⟨hr,hp,hc,hm⟩

theorem normal_form (hp : Physical s (t+1)) (hc : Canonical s (t+1+g))
    (hm : Both s t b) :
    g ∈ delays ∧ ∃ e : List Point, e.Nodup ∧ e ⊆ slots (103-g) b.r₀ b.r₁ ∧
      Excess g b e.length ∧ ∃ d q, s=pose d q (origin t g e) := by
  obtain ⟨hg,_,h₁,_,h₂⟩ := dominates hp hc (b:=b) ⟨hm.1.fits,hm.2.fits⟩
  obtain ⟨v,hs⟩ := hc.1
  obtain ⟨z,hz⟩ := split_actual hp hc hm hs
  obtain ⟨h₀,h₃⟩ := bill g hg
  refine ⟨hg,z,hz.clean,hz.room,?_,_,_,initial hp hc hs hz⟩
  exact ⟨by rw [hz.count₀,h₀.1],by rw [hz.count₁,h₃.1],
    h₁,h₂,hz.clean.length_le_of_subset hz.room⟩

theorem minimal (hp : Physical s (t+1)) (hc : Canonical s (t+1+g))
    (hm : Both s t b) (h : b.m₀=(tariff g).m₀ ∨ b.m₁=(tariff g).m₁) :
    ∃ d q, s=pose d q (origin t g []) := by
  obtain ⟨_,e,_,_,⟨a,c,_⟩,hh⟩ := normal_form hp hc hm
  have he : e=[] := List.eq_nil_of_length_eq_zero (by omega)
  rwa [he] at hh

end LangtonsAnt.Onset.Cost
