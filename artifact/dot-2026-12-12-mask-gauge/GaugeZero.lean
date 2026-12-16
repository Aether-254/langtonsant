import TurnPair

/-!
# A one-point observation box on the centered suffix
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Span

/-- Keep the entire physical board and start a new measurement at the
    origin. This observation box need not enclose the starting ink. -/
def zero (v : View) (U : Nat) : View :=
  let s := run v.s U
  ⟨translate (origin s) s,0,0,0,0⟩

variable {v : View} {U T P q n : Nat} {a : Point}

theorem start (v : View) (U : Nat) :
    (zero v U).s.pos=(0,0) ∧ (zero v U).s.dir=(run v.s U).dir :=
  ⟨centered _,rfl⟩

theorem relative (v : View) (U n : Nat) :
    (run v.s (U+n)).pos=addPoint (run v.s U).pos (run (zero v U).s n).pos := by
  rw [run_add]
  unfold zero
  dsimp only
  rw [translate_run]
  apply Prod.ext <;> simp only [translate,origin,addPoint] <;> omega

theorem keeps (v : View) (U n : Nat) :
    readColor (zero v U).s n=readColor v.s (U+n) :=
  (translate_readColor _ _ n).trans (read_at _ _ n)

theorem inclusion (v : View) (U n : Nat) : v.front (U+n) → (zero v U).front n := by
  have hx (i : Nat) : v.x (U+i)=v.x U+(zero v U).x i := congrArg Prod.fst (relative v U i)
  have hy (i : Nat) : v.yaw.x (U+i)=v.yaw.x U+(zero v U).yaw.x i := by
    rw [View.yaw_x,View.yaw_x,View.yaw_x]
    exact congrArg Prod.snd (relative v U i)
  rw [View.front_iff,View.front_iff]
  have he : v.lo U≤0+v.x U ∧ 0+v.x U≤v.hi U := by simpa using v.head_in U
  have hf : v.yaw.lo U≤0+v.yaw.x U ∧ 0+v.yaw.x U≤v.yaw.hi U := by simpa using v.yaw.head_in U
  exact Or.imp (shadow_cross hx he.1 he.2 n) (shadow_cross hy hf.1 hf.2 n)

theorem translated (h : HighwayFrom v.s U P a) : HighwayFrom (zero v U).s 0 P a := by
  intro i _
  obtain ⟨hp,hd⟩ := h (U+i) (by omega)
  rw [Nat.add_assoc,relative v U,relative v U] at hp
  rw [Nat.add_assoc,run_add v.s U,run_add v.s U] at hd
  refine ⟨?_,?_⟩
  · simp only [addPoint,Prod.mk.injEq] at hp
    exact Prod.ext (by omega) (by omega)
  unfold zero
  dsimp only
  rw [translate_run,translate_run]
  exact hd

theorem exact_after (h : HighwayFrom v.s U P a) (hp : 0<P)
    (hs : SignalCycle v.s v.a v.b v.c v.d T q) (hq : 0<q) (ht : T≤U+n) (hn : P≤n) :
    lamp (zero v U) n=lamp v (U+n) := by
  apply exhausted hp (inclusion v U)
  rw [observed_mass h hq ht hs]
  have he := (capacity (v:=zero v U) (translated h) (t:=n-P) (Nat.zero_le _)).1
  rwa [Nat.sub_add_cancel hn] at he

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.start
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.relative
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.keeps
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.inclusion
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.translated
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.exact_after
