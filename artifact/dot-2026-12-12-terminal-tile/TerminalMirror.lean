import TerminalCap
import Highway

/-!
# Exact translation on a whole eastern half-plane

A periodic pose does not in general translate the *entire* board. On
a sufficiently far eastern half-plane, however, an initially white
prefix fixes the colors even at cells never read by a future launch.
At a light terminal crossing the one-period equality in that half-plane
is also sufficient. The visible initial ink has depth at most 13 columns
and is entirely due to visits in the last five periods.
-/

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay

variable {s q : State} {v : Point} {X y : Int} {P e n : Nat}

theorem add_drift_inj (v p r : Point) : addPoint p v = addPoint r v ↔ p=r := by
  simp [addPoint,Prod.ext_iff]

def Mirrors (X : Int) (v : Point) (s q : State) : Prop :=
  q.pos=addPoint s.pos v ∧ q.dir=s.dir ∧
    ∀ r : Point, X ≤ r.1 → q.board (addPoint r v)=s.board r

private theorem mirror_flip (hpos : q.pos=addPoint s.pos v)
    (hboard : ∀ r : Point, X ≤ r.1 → q.board (addPoint r v)=s.board r)
    (r : Point) (hr : X≤r.1) :
    (step q).board (addPoint r v)=(step s).board r := by
  simp only [step,flip,hpos,add_drift_inj,hboard r hr]

private theorem move_right_add (v p : Point) (d : Direction) :
    move (addPoint p v) d=addPoint (move p d) v := by
  cases d <;> apply Prod.ext <;> simp only [move,addPoint] <;> omega

theorem Mirrors.after_step (h : Mirrors X v s q) (hx : X≤s.pos.1) :
    Mirrors X v (step s) (step q) := by
  obtain ⟨hp,hd,hb⟩ := h
  have he : (step q).dir=(step s).dir := by simp only [step,hp,hd,hb _ hx]
  refine ⟨?_,he,mirror_flip hp hb⟩
  change move q.pos (step q).dir=addPoint (move s.pos (step s).dir) v
  rw [hp,he,move_right_add]

private theorem initial_white (hw : ∀ r : Point, X≤r.1 → s.board r=false)
    {r : Point} (hr : X≤r.1) (hc : ∀ i<n, (run s i).pos≠r) :
    (run s n).board r=false := by
  induction n with
  | zero => exact hw r hr
  | succ n ih =>
    change flip (run s n).board (run s n).pos r=false
    rw [flip_other _ (Ne.symm (hc n (by omega)))]
    exact ih (fun i hi => hc i (by omega))

/-- No assumptions on visits to the left of the observation line
are needed. This is stronger than agreement on future reads alone. -/
theorem far_mirror (h : HighwayFrom s 0 P v) (hv : 0≤v.1)
    (hfar : s.pos.1+(P:Int)<X)
    (hw : ∀ r : Point, X≤r.1 → s.board r=false) (N : Nat) :
    Mirrors X v (run s N) (run s (N+P)) := by
  refine ⟨(h N (Nat.zero_le _)).1,(h N (Nat.zero_le _)).2,?_⟩
  intro r hr
  induction N with
  | zero =>
    rw [Nat.zero_add,run_zero,hw r hr]
    apply initial_white hw (by simp only [addPoint]; omega)
    intro i hi hi'
    have hhi := congrArg Prod.fst hi'
    have hb := x_le_xstart_add_time s i
    simp only [addPoint] at hhi
    omega
  | succ N ih =>
    rw [show N+1+P=N+P+1 by omega,run_succ,run_succ]
    simp only [step,flip,show (run s (N+P)).pos=addPoint (run s N).pos v from
      (h N (Nat.zero_le _)).1,add_drift_inj,ih]

structure EasternTile (s : State) (X : Int) (P : Nat) (v : Point) : Prop where
  inside : ∀ i<P, X≤(run s i).pos.1
  mirror : Mirrors X v s (run s P)

theorem EasternTile.lift (a : EasternTile s X P v) (hp : 0<P) (hv : 0≤v.1) (n : Nat) :
    X≤(run s n).pos.1 ∧ Mirrors X v (run s n) (run s (n+P)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · by_cases hi : n<P
      · exact a.inside n hi
      obtain ⟨h₁,h₂⟩ := ih (n-P) (by omega)
      have hv' := congrArg Prod.fst h₂.1
      rw [show n-P+P=n by omega] at hv'
      simp only [addPoint] at hv'
      omega
    · cases n with
      | zero => simpa only [Nat.zero_add,run_zero] using a.mirror
      | succ n =>
        obtain ⟨hx,hm⟩ := ih n (by omega)
        rw [show n+1+P=n+P+1 by omega,run_succ,run_succ]
        exact hm.after_step hx

/-- A single matching eastern tile is sufficient for a translating
infinite orbit. No conditions on the western board appear. -/
theorem EasternTile.highway (a : EasternTile s X P v) (hp : 0<P) (hv : 0≤v.1) :
    HighwayFrom s 0 P v := by
  intro i _
  obtain ⟨_,hm⟩ := a.lift hp hv i
  exact ⟨hm.1,hm.2.1⟩

theorem LightTerminal.tile (a : LightTerminal s P X e)
    (h : HighwayFrom s 0 P (3,y)) :
    EasternTile (run s (e+1)) X P (3,y) := by
  constructor
  · intro i hi
    rw [←run_add]
    exact (a.terminal i (by omega)).1
  · rw [←run_add]
    exact far_mirror h (by decide : (0:Int)≤3) a.far a.white (e+1)

/-- The translation of an eastern visit by five periods cannot
precede the last launch: it would be at least 15 columns in. -/
theorem LightTerminal.recent_visit (a : LightTerminal s P X e)
    (h : HighwayFrom s 0 P (3,y)) (hn : n≤e) (hr : X≤(run s n).pos.1) :
    n+5*P>e ∧ (run s n).pos.1≤X+12 := by
  refine ⟨?_,a.prior n hn⟩
  have hb (i : Nat) (_ : 0≤i) : (run s (i+P)).pos.1=(run s i).pos.1+3 :=
    congrArg Prod.fst (h i (Nat.zero_le _)).1
  have hs := x_period_blocks hb 5 n
  simp only [Nat.zero_add] at hs
  apply Nat.lt_of_not_ge
  intro hbad
  have hx := a.prior (P*5+n) (by omega)
  omega

theorem LightTerminal.ink (a : LightTerminal s P X e)
    (h : HighwayFrom s 0 P (3,y)) {r : Point} (hr : X≤r.1)
    (hb : (run s (e+1)).board r=true) :
    r.1≤X+12 ∧ ∃ j≤e, e<j+5*P ∧ (run s j).pos=r := by
  have hh : ∃ j≤e, (run s j).pos=r := by
    apply Classical.byContradiction
    intro hmiss
    have hf := initial_white (n:=e+1) a.white hr
      (fun i hi hei => hmiss ⟨i,by omega,hei⟩)
    rw [hf] at hb
    contradiction
  obtain ⟨j,hj,hpos⟩ := hh
  obtain ⟨ht,hx⟩ := a.recent_visit h hj (by rw [hpos];exact hr)
  exact ⟨by rw [←hpos]; exact hx,j,hj,ht,hpos⟩

#print axioms far_mirror
#print axioms EasternTile.highway
#print axioms LightTerminal.tile
#print axioms LightTerminal.ink

end LangtonsAnt.FreshPieces
