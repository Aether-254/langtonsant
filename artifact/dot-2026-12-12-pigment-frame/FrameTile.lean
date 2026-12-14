import FrameOpening

/-!
# A bounded positive witness: 25 rows of 11 diagonal weights

In the correct rotation every sufficiently late standard state has
a complete corner presentation supported in a translated copy of a
fixed 275-point shape. All unlisted black points must be west and
north of the two active slabs. This is not an assumption that a bare
275-pixel sample can certify an arbitrary board.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette
set_option maxHeartbeats 0
variable {s t : FiniteState} {a b : Int} {C : Nat} {ps : List Point} {p : Point}

/-- Row-major indexing: 25 rows, 11 levels per row. -/
def cell (a b : Int) (i : Nat) : Point :=
  let y := b-3+(i/11:Nat)
  (a+b-1+(i%11:Nat)-y,y)

def tile (a b : Int) : List Point := (List.range 275).map (cell a b)
def sample (a b : Int) (u : Board) : List Point := (tile a b).filter u

theorem tile_iff : p∈tile a b ↔
    b-3≤p.2 ∧ p.2≤b+21 ∧ a+b-1≤weight p ∧ weight p≤a+b+9 := by
  rw [tile,List.mem_map]
  constructor
  · rintro ⟨i,h,rfl⟩
    rw [List.mem_range] at h
    simp only [cell,weight]
    omega
  rintro ⟨l,u,w,v⟩
  let i := (p.2-b+3).toNat*11+(weight p-a-b+1).toNat
  have y : (i/11:Nat)=p.2-b+3 := by unfold i;omega
  have m : (i%11:Nat)=weight p-a-b+1 := by unfold i;omega
  refine ⟨i,List.mem_range.mpr (by omega),?_⟩
  unfold weight at m
  apply Prod.ext <;> simp only [cell] <;> omega

theorem sample_iff {u : Board} :
    p∈sample a b u ↔ p∈tile a b ∧ u p=true := List.mem_filter

theorem sample_length (a b : Int) (u : Board) : (sample a b u).length≤275 := by
  have x := List.length_filter_le u (tile a b)
  simpa [tile,sample] using x

theorem Gallery.off (g : Gallery s t C a b) (p : Point) (m : p∈t.black)
    (no : p∉sample a b t.toState.board) : p.1≤a-13 ∧ b+22≤p.2 := by
  have f := g.farther
  rcases g.black p m with old|⟨_,h⟩
  · have x : p.1.natAbs≤C := Nat.le_trans (Nat.le_max_left _ _) old
    have y : p.2.natAbs≤C := Nat.le_trans (Nat.le_max_right _ _) old
    omega
  have k : p∉tile a b := fun e => no (sample_iff.mpr ⟨e,by simp [FiniteState.toState,m]⟩)
  rw [tile_iff] at k
  unfold Lane weight at h
  unfold weight at k
  omega

theorem Gallery.corner (g : Gallery s t C a b) :
    Corner t (sample a b t.toState.board) := by
  obtain ⟨p,m,e⟩ := g.marker
  have near : p∈sample a b t.toState.board := by
    by_cases h : p∈sample a b t.toState.board
    · exact h
    have k := g.off p m h
    omega
  have top : p.2≤b+4 := by
    have k := (tile_iff.mp (sample_iff.mp near).1).2.2.2
    unfold weight at k
    omega
  have x := le_peak near
  have y := le_depth near
  constructor
  · intro q h
    simpa [FiniteState.toState] using (sample_iff.mp h).2
  intro q h miss
  have k := g.off q h miss
  omega

def Patch (u : Board) (ps : List Point) : Prop :=
  (∀ p∈ps, u p=true) ∧
  ∀ p, u p=true → p∉ps → p.1≤peak ps-18 ∧ -p.2≤depth ps-18

theorem patch_iff : Patch t.toState.board ps ↔ Corner t ps := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      simpa [FiniteState.toState] using h.1 p hp
    exact fun p hp => h.2 p (by simp [FiniteState.toState,hp])
  intro h
  refine ⟨fun p hp => by simp [FiniteState.toState,h.sub hp],?_⟩
  exact fun p hp => h.hidden p (by simpa [FiniteState.toState] using hp)

#print axioms tile_iff
#print axioms sample_length
#print axioms Gallery.corner
#print axioms patch_iff
end LangtonsAnt.Pigment.Frame
