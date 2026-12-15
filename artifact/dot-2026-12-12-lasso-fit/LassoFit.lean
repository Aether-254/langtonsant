import LassoSeed

/-!
# All boards realizing a fixed tape

After changing to a common frame, the initial colors on the
computed union of transient points and phase rays are forced.
All colors off that union are completely free.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Review Chord Chord.Tripod

def live (u w : List Bool) (p : Point) := (visits u w p).any fun _ => true

def world (s : State) (p : Point) : Point := addPoint s.pos (rotatePoint s.dir p)

def back (s : State) (q : Point) : Point :=
  rotatePoint (inverseRotation s.dir) (subPoint q s.pos)

def home (s : State) : State := rotateState (inverseRotation s.dir) (translate (negPoint s.pos) s)

variable {s : State} {u w : List Bool} {p q : Point} {R : Nat}

theorem back_world (s : State) (p : Point) : back s (world s p)=p := by
  rw [back,world,subPoint_addPoint,rotatePoint_inverse]

theorem world_back (s : State) (q : Point) : world s (back s q)=q := by
  rw [world,back,inverse_rotatePoint]
  apply Prod.ext <;> simp only [subPoint,addPoint] <;> omega

theorem world_near (s : State) (p : Point) :
    Near (0,0) p R ↔ Near s.pos (world s p) R := by
  unfold world
  cases s.dir <;> simp only [Near,mag,addPoint,rotatePoint] <;> omega

theorem home_pose (s : State) : (home s).pos=(0,0) ∧ (home s).dir=.north := by
  have he : addPoint (negPoint s.pos) s.pos=(0,0) := by simp [negPoint,addPoint];omega
  change rotatePoint (inverseRotation s.dir) (addPoint (negPoint s.pos) s.pos)=(0,0) ∧
    rotateDir (inverseRotation s.dir) s.dir=.north
  rw [he,rotatePoint_zero]
  cases s.dir <;> exact ⟨rfl,rfl⟩

theorem home_board (s : State) (p : Point) : (home s).board p=s.board (world s p) := by
  have hi : inverseRotation (inverseRotation s.dir)=s.dir := by cases s.dir <;> rfl
  change s.board (subPoint (rotatePoint (inverseRotation (inverseRotation s.dir)) p)
    (negPoint s.pos))=_
  rw [hi,world]
  apply congrArg s.board
  apply Prod.ext <;> simp only [negPoint,subPoint,addPoint] <;> omega

theorem home_reads (s : State) (i : Nat) : readColor (home s) i=readColor s i := by
  rw [home,rotate_readColor,translate_readColor]

theorem Source.live (h : Source u w s) :
    Lasso.live u w p=true ↔ ∃ i, (run s i).pos=p := by
  simp only [Lasso.live,List.any_eq_true,h.visits,and_true]

theorem marked_live (h : Realizable u w) (hp : p∈(seed u w).black) : live u w p=true := by
  have hs := build h
  have hf : FiniteWord (seed u w).toState :=
    ⟨_,(seed u w).finiteSupport,fun _ => rfl⟩
  exact hs.live.mpr ((hs.marks hf).mp hp).1

theorem cylinder (h : Realizable u w) :
    Runs u w s ↔ ∀ p, live u w p=true →
      (seed u w).toState.board p=s.board (world s p) := by
  have hs := build h
  have hm : Footprint.Match (seed u w).toState (home s) :=
    ⟨(home_pose s).1.symm,(home_pose s).2.symm⟩
  constructor
  · intro hr p hp
    obtain ⟨j,hj⟩ := hs.live.mp hp
    have hx : Same (seed u w).toState (home s) (j+1) := by
      intro i _
      rw [home_reads,hs.tape i,hr i]
    have he := (Clock.same_iff hm).mp hx j (by omega)
    rwa [hj,home_board] at he
  · intro hc i
    have hx : Same (seed u w).toState (home s) (i+1) := by
      apply (Clock.same_iff hm).mpr
      intro j _
      rw [home_board]
      exact hc _ (hs.live.mpr ⟨j,rfl⟩)
    have he := hx i (by omega)
    rw [home_reads,hs.tape i] at he
    exact he.symm

theorem necessary (h : Realizable u w) (hs : Runs u w s) (hp : p∈(seed u w).black) :
    s.board (world s p)=true := by
  rw [←(cylinder h).mp hs p (marked_live h hp)]
  exact decide_eq_true hp

theorem either (h : Realizable u w) (hs : Runs u w s) (hq : s.board q=true) :
    back s q∈(seed u w).black ∨ live u w (back s q)=false := by
  cases he : live u w (back s q) with
  | false => exact .inr rfl
  | true =>
    have hu := (cylinder h).mp hs _ he
    rw [world_back,hq] at hu
    exact .inl (of_decide_eq_true hu)

theorem minimum_radius (h : Realizable u w) (hs : Runs u w s) (hl : Local s R) :
    Local (seed u w).toState R := by
  intro p hp
  exact (world_near s p).mpr (hl _ (necessary h hs (of_decide_eq_true hp)))

theorem required_subset (hp : 0<w.length) {f : FiniteState} (hf : Runs u w f.toState) :
    (seed u w).black.map (world f.toState) ⊆ f.black := by
  have h : Realizable u w := ⟨hp,f.toState,f.finiteSupport,hf⟩
  intro p he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  exact of_decide_eq_true (necessary h hf hq)

theorem required_unique (s : State) (u w : List Bool) :
    ((seed u w).black.map (world s)).Nodup := by
  apply List.pairwise_map.mpr
  apply (unique_marks u w).imp
  intro p q h e
  have hm := congrArg (back s) e
  rw [back_world,back_world] at hm
  exact h hm

theorem least (hp : 0<w.length) {f : FiniteState} (hf : Runs u w f.toState) :
    (seed u w).black.length≤f.black.length := by
  have hl := (required_unique _ _ _).length_le_of_subset (required_subset hp hf)
  rwa [List.length_map] at hl

#print axioms world_near
#print axioms Source.live
#print axioms cylinder
#print axioms necessary
#print axioms either
#print axioms minimum_radius
#print axioms required_subset
#print axioms required_unique
#print axioms least
end LangtonsAnt.Oblique.Clock.Lasso

/-!
# A finite-list test for a candidate board

The test below never advances the candidate ant. It compares
only the mandatory marks and candidate black cells on live rays.
-/
namespace LangtonsAnt.Oblique.Clock.Lasso
open Ink Chord Chord.Tripod

def inspect (u w : List Bool) (f : FiniteState) :=
  let must := (seed u w).black
  must.all (fun p => f.toState.board (world f.toState p)) &&
  f.black.all (fun q =>
    let p := back f.toState q
    !live u w p || decide (p∈must))

def testBoard (u w : List Bool) (f : FiniteState) := verify u w && inspect u w f

variable {u w : List Bool} {f : FiniteState}

theorem inspect_iff (h : Realizable u w) : inspect u w f=true ↔ Runs u w f.toState := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb⟩
    apply (cylinder h).mpr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact fun he => ha p (of_decide_eq_true he)
    · intro he
      have hh := hb _ (of_decide_eq_true he)
      rw [back_world,hp] at hh
      exact decide_eq_true (hh.resolve_left (by decide))
  · intro hs
    refine ⟨fun _ hp => necessary h hs hp,?_⟩
    intro q hq
    exact (either h hs (decide_eq_true hq)).symm

theorem testBoard_iff :
    testBoard u w f=true ↔ 0<w.length ∧ Runs u w f.toState := by
  rw [testBoard,Bool.and_eq_true,verify_iff]
  constructor
  · rintro ⟨h,ht⟩
    exact ⟨h.1,(inspect_iff h).mp ht⟩
  · rintro ⟨hp,hf⟩
    have h : Realizable u w := ⟨hp,_,f.finiteSupport,hf⟩
    exact ⟨h,(inspect_iff h).mpr hf⟩

#print axioms inspect_iff
#print axioms testBoard_iff
#eval testBoard [] highwayWord highwaySeed
#eval inspect [] highwayWord ⟨[],(0,0),.north⟩
end LangtonsAnt.Oblique.Clock.Lasso
