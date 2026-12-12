import TerminalRay
import AxisTenSpeed

/-!
# Compact initial board of a terminal period

Any finite-support translating orbit in this range has a representative
at the origin facing east, with its entire initial board encoded by
13 × 95 bits. The western half-plane may be reset to white. No assertion
is made that every such bit pattern is reachable or gives a tile.
-/

namespace LangtonsAnt.FreshPieces
open EastExcursionReplay

variable {s q : State} {P T e : Nat} {X y : Int} {v : Point}

theorem EasternTile.slide (a : EasternTile s X P v) (w : Point) :
    EasternTile (translate w s) (w.1+X) P v := by
  constructor
  · intro i hi
    rw [translate_run]
    change w.1+X ≤ w.1+(run s i).pos.1
    have := a.inside i hi
    omega
  · rw [translate_run]
    obtain ⟨hp,hd,hb⟩ := a.mirror
    refine ⟨?_,hd,?_⟩
    · change addPoint w (run s P).pos=addPoint (addPoint w s.pos) v
      rw [hp,addPoint_assoc]
    · intro r hr
      change (run s P).board (subPoint (addPoint r v) w)=s.board (subPoint r w)
      have he : subPoint (addPoint r v) w=addPoint (subPoint r w) v := by
        apply Prod.ext <;> simp only [subPoint,addPoint] <;> omega
      rw [he,hb _ (by simp only [subPoint]; omega)]

theorem EasternTile.reset_west (a : EasternTile s X P v) (hv : 0≤v.1)
    (hp : q.pos=s.pos) (hd : q.dir=s.dir)
    (hb : ∀ r : Point, X≤r.1 → q.board r=s.board r) : EasternTile q X P v := by
  have agree (i : Nat) (hi : i≤P) : Mirrors X (0,0) (run s i) (run q i) := by
    induction i with
    | zero =>
      rw [run_zero,run_zero]
      exact ⟨by rw [hp,addPoint_zero],hd,fun r hr => by rw [addPoint_zero,hb r hr]⟩
    | succ i ih =>
      exact (ih (by omega)).after_step (a.inside i (by omega))
  constructor
  · intro i hi
    rw [(agree i (by omega)).1,addPoint_zero]
    exact a.inside i hi
  · obtain ⟨hp',hd',hb'⟩ := agree P (Nat.le_refl _)
    refine ⟨?_,?_,?_⟩
    · rw [hp',addPoint_zero,a.mirror.1,hp]
    · rw [hd',a.mirror.2.1,hd]
    · intro r hr
      have he := hb' (addPoint r v) (by simp only [addPoint];omega)
      rw [addPoint_zero] at he
      rw [he,a.mirror.2.2 r hr,hb r hr]

abbrev Patch := Fin 13 → Fin 95 → Bool

def patchBoard (f : Patch) (r : Point) : Bool :=
  if h : 0≤r.1 ∧ r.1≤12 ∧ -47≤r.2 ∧ r.2≤47 then
    f ⟨r.1.toNat,by omega⟩ ⟨(r.2+47).toNat,by omega⟩
  else false

def patchState (f : Patch) : State := ⟨patchBoard f,(0,0),.east⟩

def patchCells : List Point :=
  (List.range 13).flatMap fun i : Nat => (List.range 95).map fun j : Nat =>
    ((i:Int),(j:Int)-47)

theorem patch_mem {f : Patch} {r : Point} (h : (patchState f).board r=true) :
    r∈patchCells := by
  change patchBoard f r=true at h
  unfold patchBoard at h
  split at h
  · refine List.mem_flatMap.mpr ⟨r.1.toNat,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨(r.2+47).toNat,List.mem_range.mpr (by omega),?_⟩
    apply Prod.ext <;> simp only <;> omega
  · contradiction

theorem patch_finite (f : Patch) : FiniteSupport (patchState f).board :=
  ⟨patchCells,fun _ => patch_mem⟩

private theorem restrict_patch (hq : q.pos=(0,0)) (hd : q.dir=.east)
    (hb : ∀ r : Point, 0≤r.1 → q.board r=true →
      r.1≤12 ∧ -47≤r.2 ∧ r.2≤47)
    (a : EasternTile q 0 P (3,y)) : ∃ f : Patch, EasternTile (patchState f) 0 P (3,y) := by
  let f : Patch := fun i j => q.board ((i.val:Int),(j.val:Int)-47)
  refine ⟨f,a.reset_west (by decide : (0:Int)≤3) hq.symm hd.symm ?_⟩
  intro r hr
  change patchBoard f r=q.board r
  unfold patchBoard
  split
  · have he : ((r.1.toNat:Int),((r.2+47).toNat:Int)-47)=r := by
      apply Prod.ext <;> simp only <;> omega
    exact congrArg q.board he
  · symm
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_,_,_⟩ := hb r hr h
    omega

theorem LightTerminal.compact (a : LightTerminal s P X e)
    (h : HighwayFrom s 0 P (3,y)) (hP : P≤134) (hy : -3≤y ∧ y≤3) :
    ∃ f : Patch, EasternTile (patchState f) 0 P (3,y) := by
  let z := run s (e+1)
  let w : Point := (-X,-z.pos.2)
  have hs := (a.tile h).slide w
  rw [show w.1+X=0 by dsimp [w];omega] at hs
  obtain ⟨hp,hd⟩ := crossing_pose a.last.1
  have hx : z.pos.1=X := congrArg Prod.fst hp
  have hq : (translate w z).pos=(0,0) := by
    apply Prod.ext <;> simp only [translate,addPoint,w] <;> omega
  apply restrict_patch hq hd _ hs
  intro r hr hb
  change z.board (subPoint r w)=true at hb
  have he := a.rect h hP hy (r:=subPoint r w) (by simp only [subPoint,w]; omega) hb
  change (subPoint r w).1≤X+12 ∧ -47≤(subPoint r w).2-z.pos.2 ∧
    (subPoint r w).2-z.pos.2≤47 at he
  simp only [subPoint,w] at he
  omega

theorem three_column_patch_iff (hp : 0<P) (hP : P≤134) (y : Int) :
    (∃ (s : State) (T : Nat), FiniteSupport s.board ∧ HighwayFrom s T P (3,y)) ↔
    (∃ f : Patch, EasternTile (patchState f) 0 P (3,y)) := by
  constructor
  · rintro ⟨s,T,hf,h⟩
    have hw := h.forty_two_mul_linf hf
    have hy : -3≤y ∧ y≤3 := by simp only at hw; omega
    have ha : HighwayFrom (run s T) 0 P (3,y) := by
      intro i _
      rw [←run_add,←run_add,←Nat.add_assoc]
      exact h (T+i) (by omega)
    obtain ⟨X,_,e,a⟩ := far_light_terminal ha hp hP (finiteSupport_run s hf T) 0
    exact a.compact ha hP hy
  · rintro ⟨f,a⟩
    exact ⟨patchState f,0,patch_finite f,a.highway hp (by decide : (0:Int)≤3)⟩

#print axioms EasternTile.reset_west
#print axioms LightTerminal.compact
#print axioms three_column_patch_iff

end LangtonsAnt.FreshPieces
