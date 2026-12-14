import UnitDiagonalReduction
import PeriodicWordRealization
import TwoCellDiagonalExtremal

/-!
# Exact transverse span for diagonal translating tails

Choose a phase within the first period whose heading aligns the drift
with (k,−k). The full band's two endpoint witnesses are within the
original first period, not merely somewhere on a later orbit.
-/
namespace LangtonsAnt.DiagonalFrame

def transverse (v p : Point) : Int := if v.1=v.2 then p.1-p.2 else p.1+p.2

/-- Width, not the number of integer rows. Both walls are attained. -/
def Exact (s : State) (T : Nat) (v : Point) (W : Int) : Prop :=
  ∃ B : Int, (∀ n, T ≤ n →
      B ≤ transverse v (run s n).pos ∧ transverse v (run s n).pos ≤ B+W) ∧
    (∃ i, T ≤ i ∧ transverse v (run s i).pos = B) ∧
    (∃ j, T ≤ j ∧ transverse v (run s j).pos = B+W)

variable {s : State} {T P : Nat} {v : Point} {W : Int}

theorem Exact.minimal (h : Exact s T v W) {B V : Int}
    (hV : ∀ n, T ≤ n →
      B ≤ transverse v (run s n).pos ∧ transverse v (run s n).pos ≤ B+V) :
    W ≤ V := by
  obtain ⟨b,_,⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := h
  have := hV i hi
  have := hV j hj
  omega

theorem Exact.unique (h : Exact s T v W) {V : Int} (g : Exact s T v V) : W = V := by
  apply Int.le_antisymm
  · obtain ⟨_,hg,_⟩ := g
    exact h.minimal hg
  · obtain ⟨_,hh,_⟩ := h
    exact g.minimal hh

theorem Exact.diff (h : Exact s T v W) {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    transverse v (run s i).pos - transverse v (run s j).pos ≤ W := by
  obtain ⟨_,hh,_⟩ := h
  have := hh i hi
  have := hh j hj
  omega

theorem choose_heading (hf : FiniteSupport s.board) (hp : 0 < P)
    (h : HighwayFrom s T P v) (d : Direction) :
    ∃ t, t < P ∧ (run s (T+t)).dir=d := by
  have hc := periodic_tail_consistent_at_start hf hp h
  obtain ⟨t,ht,hd⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir hc hp
    (rotateDir (inverseRotation (run s T).dir) d)
  exact ⟨t,ht,by rw [UnitDiagonal.run_dir_wordTrace,hd,inverse_rotateDir]⟩

/-- Aligning a cyclic block rotates displacements as well as its drift. -/
theorem aligned_wordPos (s : State) (T i : Nat) :
    wordPos (fun n => readColor s (T+n)) i =
      rotatePoint (inverseRotation (run s T).dir)
        (addPoint (negPoint (run s T).pos) (run s (T+i)).pos) := by
  let a := run s T
  let b := normalize a.dir a.pos a
  have hp : b.pos=(0,0) := by
    change rotatePoint (inverseRotation a.dir) (addPoint (negPoint a.pos) a.pos)=(0,0)
    rw [show addPoint (negPoint a.pos) a.pos = (0,0) by
      apply Prod.ext <;> simp [addPoint,negPoint] <;> omega,rotatePoint_zero]
  have hd : b.dir=.north := by
    change rotateDir (inverseRotation a.dir) a.dir=.north
    simpa using rotateDir_inverse a.dir .north
  have hr : readColor b = (fun n => readColor s (T+n)) := by
    funext n
    rw [show readColor b n = readColor a n from normalize_readColor _ _ _ _]
    simp only [readColor,a,← run_add]
  rw [←hr,wordPos_reads hp hd]
  unfold b
  rw [normalize_run]
  unfold a
  rw [←run_add]
  rfl

private theorem compass {k : Nat} (hk : 0 < k) (hx : v.1.natAbs=k) (hy : v.2.natAbs=k) :
    ∃ d, rotatePoint (inverseRotation d) v = ((k : Int),-(k : Int)) ∧
      ((∀ p, layer (rotatePoint (inverseRotation d) p) = transverse v p) ∨
       (∀ p, layer (rotatePoint (inverseRotation d) p) = -(transverse v p))) := by
  obtain ⟨x,y⟩ := v
  dsimp at hx hy
  have ax : x = k ∨ x = -(k:Int) := by omega
  have ay : y = k ∨ y = -(k:Int) := by omega
  rcases ax with ax|ax <;> rcases ay with ay|ay <;> rw [ax,ay]
  · refine ⟨.west,rfl,.inr ?_⟩
    intro p;simp [layer,weight,rotatePoint,inverseRotation,transverse];omega
  · refine ⟨.north,rfl,.inl ?_⟩
    intro p;simp [layer,weight,rotatePoint,inverseRotation,transverse];omega
  · refine ⟨.south,by simp [rotatePoint,inverseRotation],.inr ?_⟩
    intro p;simp [layer,weight,rotatePoint,inverseRotation,transverse];split <;> omega
  · refine ⟨.east,by simp [rotatePoint,inverseRotation],.inl ?_⟩
    intro p;simp [layer,weight,rotatePoint,inverseRotation,transverse];omega

theorem transverse_period (h : HighwayFrom s T P v) (hv : v.1.natAbs=v.2.natAbs)
    {n : Nat} (hn : T ≤ n) :
    transverse v (run s (n+P)).pos = transverse v (run s n).pos := by
  rw [(h n hn).1]
  unfold transverse
  dsimp
  split <;> omega

/-- Any tail value appears in the very first cyclic block. -/
theorem fold (h : HighwayFrom s T P v) (hp : 0 < P) (hv : v.1.natAbs=v.2.natAbs)
    {n : Nat} (hn : T ≤ n) :
    ∃ i, i < P ∧ transverse v (run s n).pos = transverse v (run s (T+i)).pos := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h₁ : n < T+P
    · exact ⟨n-T,by omega,by rw [show T+(n-T)=n by omega]⟩
    · obtain ⟨i,hi,he⟩ := ih (n-P) (by omega) (by omega)
      refine ⟨i,hi,?_⟩
      have h₂ := transverse_period h hv (show T ≤ n-P by omega)
      rw [show n-P+P=n by omega] at h₂
      exact h₂.trans he

theorem Exact.first (hW : Exact s T v W) (h : HighwayFrom s T P v)
    (hp : 0 < P) (hv : v.1.natAbs=v.2.natAbs) :
    ∃ i < P, ∃ j < P,
      transverse v (run s (T+i)).pos - transverse v (run s (T+j)).pos = W := by
  obtain ⟨b,_,⟨j,hj,ej⟩,⟨i,hi,ei⟩⟩ := hW
  obtain ⟨u,hu,eu⟩ := fold h hp hv hi
  obtain ⟨z,hz,ez⟩ := fold h hp hv hj
  exact ⟨u,hu,z,hz,by omega⟩

private theorem exact_of_block (h : HighwayFrom s T P v) (hp : 0 < P)
    (hv : v.1.natAbs=v.2.natAbs) {U : Nat} (hu : T ≤ U) (hu' : U ≤ T+P)
    {B W : Int}
    (hb : ∀ i, i < P →
      B ≤ transverse v (run s (U+i)).pos ∧ transverse v (run s (U+i)).pos ≤ B+W)
    (hl : ∃ i, i < P ∧ transverse v (run s (U+i)).pos = B)
    (hr : ∃ i, i < P ∧ transverse v (run s (U+i)).pos = B+W) :
    Exact s T v W := by
  obtain ⟨i,_,ei⟩ := hl
  obtain ⟨j,_,ej⟩ := hr
  refine ⟨B,?_,⟨U+i,by omega,ei⟩,⟨U+j,by omega,ej⟩⟩
  intro n hn
  have hU : HighwayFrom s U P v := fun m hm => h m (by omega)
  obtain ⟨a,ha,he⟩ := fold hU hp hv (show U ≤ n+P by omega)
  rw [transverse_period h hv hn] at he
  rw [he]
  exact hb a ha

/-- Generic change of frame. In particular the resulting width is
    intrinsic and both extrema occur at phases of the original tail. -/
theorem aligned (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hp : 0 < P) {k : Nat} (hk : 0 < k)
    (hx : v.1.natAbs=k) (hy : v.2.natAbs=k) :
    ∃ r, ConsistentWord P r ∧ wordDrift P r=((k:Int),-(k:Int)) ∧
      Exact s T v (layerWidth P r) := by
  obtain ⟨d,hd,hsgn⟩ := compass hk hx hy
  obtain ⟨t,ht,hdt⟩ := choose_heading hf hp h d
  let U := T+t
  let r := fun i => readColor s (U+i)
  have hu : HighwayFrom s U P v := fun n hn => h n (by unfold U at hn;omega)
  have hc : ConsistentWord P r := periodic_tail_consistent_at_start hf hp hu
  have hd' : (run s U).dir=d := hdt
  have hv : v.1.natAbs = v.2.natAbs := hx.trans hy.symm
  refine ⟨r,hc,?_,?_⟩
  · unfold r
    rw [UnitDiagonal.wordDrift_of_highway hu,hd',hd]
  let D := transverse v (run s U).pos
  have e (i : Nat) :
      layer (wordPos r i) =
        layer (rotatePoint (inverseRotation d) (run s (U+i)).pos) -
        layer (rotatePoint (inverseRotation d) (run s U).pos) := by
    unfold r
    rw [aligned_wordPos,hd',rotatePoint_add,TwoCellDiagonal.layer_addPoint]
    cases d <;> simp [inverseRotation,rotatePoint,layer,weight,negPoint] <;> omega
  obtain ⟨a,ha,ea⟩ := exists_botLayer_phase (w:=r) hp
  obtain ⟨b,hb,eb⟩ := exists_topLayer_phase (w:=r) hp
  rcases hsgn with hpos|hneg
  · simp only [hpos] at e
    apply exact_of_block h hp hv (show T ≤ U by unfold U;omega)
      (by unfold U;omega) (B:=botLayer P r+D)
    · intro i hi
      have := botLayer_le_layer (w:=r) hi
      have := layer_le_topLayer (w:=r) hi
      have := e i
      unfold layerWidth D
      omega
    · exact ⟨a,ha,by have := e a;unfold D;omega⟩
    · exact ⟨b,hb,by have := e b;unfold layerWidth D;omega⟩
  · simp only [hneg] at e
    apply exact_of_block h hp hv (show T ≤ U by unfold U;omega)
      (by unfold U;omega) (B:=D-topLayer P r)
    · intro i hi
      have := botLayer_le_layer (w:=r) hi
      have := layer_le_topLayer (w:=r) hi
      have := e i
      unfold layerWidth D
      omega
    · exact ⟨b,hb,by have := e b;unfold D;omega⟩
    · exact ⟨a,ha,by have := e a;unfold layerWidth D;omega⟩

theorem positive (h : HighwayFrom s T P v) (hx : 0 < v.1.natAbs) : 0 < P := by
  by_cases hp : P=0
  · subst P
    have he := congrArg Prod.fst (h T (Nat.le_refl _)).1
    simp only [Nat.add_zero] at he
    omega
  · omega

/-- Reversing the correspondence preserves the actual width, not only
    membership in a possibly larger strip. -/
theorem realize {r : Nat → Bool} {k : Nat} (hk : 0 < k)
    (hc : ConsistentWord P r) (hd : wordDrift P r = ((k:Int),-(k:Int))) :
    ∃ s, FiniteSupport s.board ∧ HighwayFrom s 0 P ((k:Int),-(k:Int)) ∧
      s.dir=.north ∧ (∀ n, readColor s n = r (n%P)) ∧
      Exact s 0 ((k:Int),-(k:Int)) (layerWidth P r) := by
  obtain ⟨s,hf,h,hr⟩ := hc.realizable hc.period_pos
  rw [hd] at h
  have he : (fun i => readColor s (0+i)) = repeatWord P r := by
    funext i
    rw [Nat.zero_add,hr];rfl
  have hdir : s.dir=.north := by
    have hh := UnitDiagonal.wordDrift_of_highway h
    rw [he,repeatWord_drift,hd,run_zero] at hh
    cases hs : s.dir <;> simp [hs,inverseRotation,rotatePoint] at hh ⊢ <;> omega
  refine ⟨s,hf,h,hdir,hr,?_⟩
  have et (p : Point) : transverse ((k:Int),-(k:Int)) p = layer p := by
    unfold transverse
    rw [ite_eq_right (by dsimp;omega)]
    rfl
  have e (i : Nat) (hi : i < P) :
      transverse ((k:Int),-(k:Int)) (run s (0+i)).pos = layer (wordPos r i) + layer s.pos := by
    have ha := aligned_wordPos s 0 i
    rw [he,run_zero,hdir] at ha
    have hw : wordPos (repeatWord P r) i = wordPos r i :=
      congrArg Prod.fst (repeatWord_trace r (Nat.le_of_lt hi))
    rw [hw] at ha
    rw [et,ha]
    simp [layer,weight,negPoint,addPoint,rotatePoint,inverseRotation]
    omega
  obtain ⟨a,ha,ea⟩ := exists_botLayer_phase (w:=r) hc.period_pos
  obtain ⟨b,hb,eb⟩ := exists_topLayer_phase (w:=r) hc.period_pos
  apply exact_of_block h hc.period_pos (by dsimp;omega) (Nat.le_refl _) (by omega)
    (B:=botLayer P r + layer s.pos)
  · intro i hi
    rw [e i hi]
    have := botLayer_le_layer (w:=r) hi
    have := layer_le_topLayer (w:=r) hi
    unfold layerWidth
    omega
  · exact ⟨a,ha,by rw [e a ha,ea]⟩
  · exact ⟨b,hb,by rw [e b hb,eb];unfold layerWidth;omega⟩

theorem exists_iff {k : Nat} (hk : 0 < k) (P : Nat) (W : Int) :
    (∃ s T v, FiniteSupport s.board ∧ HighwayFrom s T P v ∧
      v.1.natAbs=k ∧ v.2.natAbs=k ∧ Exact s T v W) ↔
    (∃ r, ConsistentWord P r ∧ wordDrift P r=((k:Int),-(k:Int)) ∧ layerWidth P r=W) := by
  constructor
  · rintro ⟨s,T,v,hf,h,hx,hy,hw⟩
    obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) hk hx hy
    exact ⟨r,hc,hd,he.unique hw⟩
  · rintro ⟨r,hc,hd,rfl⟩
    obtain ⟨s,hf,h,_,_,hw⟩ := realize hk hc hd
    exact ⟨s,0,_,hf,h,by simp,by simp,hw⟩

end LangtonsAnt.DiagonalFrame
