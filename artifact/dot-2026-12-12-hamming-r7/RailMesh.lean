import RailBend
import RailOrder

/-!
# A common 28-by-28 grid for radii up to seven

Each coordinate list has the anchor marks, the head, both neighbors
of these coordinates, and the two exceptional positions for each
side supplied by the isolated-edge comparison.
-/
namespace LangtonsAnt.Hamming.Rails
open BoardTrace

def pad (xs : List Int) := xs ++ xs.map (fun y => y-1) ++ xs.map (fun y => y+1)

theorem pad_length (xs : List Int) : (pad xs).length=3*xs.length := by
  simp [pad]
  omega

theorem pad_mem {xs : List Int} {y z : Int} (h : y∈xs) (he : (z-y).natAbs≤1) :
    z∈pad xs := by
  have hh : z=y ∨ z=y-1 ∨ z=y+1 := by omega
  simp only [pad,List.mem_append]
  rcases hh with rfl|rfl|rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (List.mem_map.mpr ⟨y,h,rfl⟩))
  · exact Or.inr (List.mem_map.mpr ⟨y,h,rfl⟩)

variable {p : Point} {d : Direction} {s u : State} {c : Board} {k i : Nat} {a : Anchor s c k}

theorem agree (a : Anchor s c k) (b : Bool) (q : Point) (hq : q.1∉line a b) :
    (run (rotateState (rot b) s) a.time).board q=ref b c q := by
  rw [rotate_run]
  let z := rotatePoint (inverseRotation (rot b)) q
  have he : coord b z=q.1 := by rw [← first];simp only [z,inverse_rotatePoint]
  change (run s a.time).board z=c z
  apply Classical.byContradiction
  intro hn
  exact hq (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨z,a.cover _ hn,he⟩)))

def Ready (a : Anchor s c k) (p : Point) (d : Direction) (b : Bool) (X : List Int) :=
  ∀ j, (run s j).pos=p → (run s j).dir=d →
    Screen (rotatePoint (rot b) p) (line a b) X (ref b c) (rotateState (rot b) (run s j))

theorem ready (a : Anchor s c k) (hp : (run s a.time).pos=p)
    (hd : (run s a.time).dir=d) (hk : k≤7) (b : Bool) :
    ∃ X : List Int, X.length≤28 ∧ Ready a p d b X := by
  obtain ⟨L,hL,hl⟩ := edge_trim (rotatePoint (rot b) p) (rotateDir (rot b) d)
    (ref b c) (rotateState (rot b) s) true
  obtain ⟨U,hU,hu⟩ := edge_trim (rotatePoint (rot b) p) (rotateDir (rot b) d)
    (ref b c) (rotateState (rot b) s) false
  let X := pad (line a b) ++ (L++U)
  refine ⟨X,?_,?_⟩
  · unfold X
    rw [List.length_append,List.length_append,pad_length]
    have := line_length a b
    omega
  intro j hj hj'
  have hp' : (run (rotateState (rot b) s) j).pos=rotatePoint (rot b) p := by
    rw [rotate_run];exact congrArg (rotatePoint (rot b)) hj
  have hd' : (run (rotateState (rot b) s) j).dir=rotateDir (rot b) d := by
    rw [rotate_run];exact congrArg (rotateDir (rot b)) hj'
  refine ⟨fun z h => List.mem_append.mpr (Or.inl (pad_mem h (by omega))),
    List.mem_cons.mpr (Or.inl (by rw [first,hp])),?_,
    paired_line a b (hj.trans hp.symm) (X:=line a b) (fun _ h => h),?_,?_⟩
  · intro y hy z hz
    have hn : ¬(z-y).natAbs≤1 := fun h => hz (List.mem_append.mpr (Or.inl (pad_mem hy h)))
    omega
  · rw [← rotate_run]
    apply noTriple (j:=a.time) _ _ (agree a b)
    · rw [hp',rotate_run]
      exact congrArg (rotatePoint (rot b)) hp.symm
    · rw [hd',rotate_run]
      exact congrArg (rotateDir (rot b)) hd.symm
  · intro e x m n he hx hh
    rw [← rotate_run] at hh
    cases e
    · exact hu j hp' hd' _ _ _ he
        (fun h => hx (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr h))))) hh
    · exact hl j hp' hd' _ _ _ he
        (fun h => hx (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h))))) hh

theorem rotated_mark (b : Bool) (u : State) (c : Board) (t : Point) :
    (rotateState (rot b) u).board (rotatePoint (rot b) t) ≠ ref b c (rotatePoint (rot b) t) ↔
    u.board t≠c t := by simp only [rotateState,ref,rotatePoint_inverse]

theorem twist_rot (b : Bool) (t : Point) :
    twist b (rotatePoint (rot b) t) = rotatePoint (rot (!b)) t := by
  cases b <;> simp [twist,row,rot,rotatePoint]

theorem turn_mark (b : Bool) (u : State) (c : Board) (t : Point) :
    (rotateState (rot b) u).board t ≠ ref b c t ↔
    (rotateState (rot (!b)) u).board (twist b t) ≠ ref (!b) c (twist b t) := by
  obtain ⟨z,rfl⟩ : ∃ z, t=rotatePoint (rot b) z :=
    ⟨rotatePoint (inverseRotation (rot b)) t,(inverse_rotatePoint _ _).symm⟩
  rw [twist_rot,rotated_mark,rotated_mark]

def Oriented (a : Anchor s c k) (p : Point) (b : Bool) (u : State) :=
  Paid b (rotatePoint (rot b) p) (line a b) (line a (!b)) (ref b c) (rotateState (rot b) u)

theorem oriented {Z : Bool → List Int} (hz : ∀ b, Ready a p d b (Z b))
    (hk : k≤7) (hi : Hit p d c k (run s i)) (hc : Crowded p c (run s i))
    (hg : Clean c (Anchor.grid (Z false) (Z true)) (run s i))
    (b : Bool) (hw : Wide (rotatePoint (rot b) p) (ref b c) (Z b) (rotateState (rot b) (run s i))) :
    Oriented a p b (run s i) ∨ Oriented a p (!b) (run s i) := by
  have hS := hz b i hi.1 hi.2.1
  have hT := hz (!b) i hi.1 hi.2.1
  have hu := spin_crowded hc (!b)
  rw [← twist_rot] at hT hu
  unfold Oriented
  rw [Bool.not_not,← twist_rot]
  apply classify (spins hi.2.2 b) (spins hi.2.2 (!b)) hk hw hS hT hu (turn_mark b _ _)
  intro q hq hx hy
  obtain ⟨t,rfl⟩ : ∃ t, q=rotatePoint (rot b) t :=
    ⟨rotatePoint (inverseRotation (rot b)) q,(inverse_rotatePoint _ _).symm⟩
  rw [rotated_mark] at hq
  rw [twist_rot,first] at hy
  have h := hS.base hx
  rw [first] at h
  apply hq
  apply hg
  cases b
  · exact Anchor.grid_mem h hy
  · exact Anchor.grid_mem hy h

theorem mesh {X Y : List Int} (hx : Ready a p d false X) (hy : Ready a p d true Y)
    (hk : k≤7) (hi : Hit p d c k (run s i)) (hc : Crowded p c (run s i))
    (hg : Clean c (Anchor.grid X Y) (run s i)) :
    Oriented a p false (run s i) ∨ Oriented a p true (run s i) := by
  let Z := fun b : Bool => if b then Y else X
  have hz (b : Bool) : Ready a p d b (Z b) := by
    cases b
    · exact hx
    · exact hy
  have hu := hx _ hi.1 hi.2.1
  have hv := hy _ hi.1 hi.2.1
  rcases split_axis hc (hu.base hu.head) (hv.base hv.head) hg with h|h
  · exact oriented hz hk hi hc hg false h
  · exact (oriented hz hk hi hc hg true h).symm

end LangtonsAnt.Hamming.Rails
