import RippleBit
import Symmetry

/-!
# Two finite boards cannot have forever complementary reads

After putting both ants at the origin heading north, different reads
mirror the next step. Mirrored flips preserve the initial disagreement
set exactly. Thus every cell reached through a prefix of different
reads lies in a fixed finite union, impossible for an infinite prefix.
-/
namespace LangtonsAnt.Ripple

def mirror (p : Point) : Point := (-p.1,p.2)

def swap : Direction → Direction
  | .north => .north
  | .south => .south
  | .east => .west
  | .west => .east

theorem twice_mirror (p : Point) : mirror (mirror p)=p := by simp [mirror]

theorem mirror_move (p : Point) (d : Direction) :
    move (mirror p) (swap d)=mirror (move p d) := by
  cases d <;> simp [mirror,swap,move] <;> omega

theorem swap_turn (d : Direction) {a b : Bool} (h : a≠b) :
    turn b (swap d)=swap (turn a d) := by
  cases d <;> cases a <;> cases b <;> first | contradiction | rfl

theorem flip_agreement (A B : Board) (p q : Point) :
    (flip A q p = flip B (mirror q) (mirror p)) ↔ A p=B (mirror p) := by
  by_cases he : p=q
  · subst p; simp
  · have hm : mirror p ≠ mirror q := by
      intro h
      exact he ((twice_mirror p).symm.trans ((congrArg mirror h).trans (twice_mirror q)))
    rw [flip_other A he,flip_other B hm]

def Opposite (a b : State) (n : Nat) := ∀ i, i<n → readColor a i ≠ readColor b i

variable {a b : State} {n : Nat}

theorem mirrored (hp : b.pos=mirror a.pos) (hd : b.dir=swap a.dir)
    (h : Opposite a b n) :
    (run b n).pos=mirror (run a n).pos ∧ (run b n).dir=swap (run a n).dir ∧
    ∀ p, ((run a n).board p=(run b n).board (mirror p)) ↔ a.board p=b.board (mirror p) := by
  induction n with
  | zero => exact ⟨hp,hd,fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨he,hh,hg⟩ := ih (fun i hi => h i (by omega))
    have hturn : (run b (n+1)).dir = swap (run a (n+1)).dir := by
      change turn (readColor b n) (run b n).dir = swap (turn (readColor a n) (run a n).dir)
      rw [hh,swap_turn _ (h n (by omega))]
    refine ⟨?_,hturn,?_⟩
    · change move (run b n).pos (run b (n+1)).dir =
        mirror (move (run a n).pos (run a (n+1)).dir)
      rw [he,hturn,mirror_move]
    · intro p
      change flip (run a n).board (run a n).pos p =
          flip (run b n).board (run b n).pos (mirror p) ↔ _
      rw [he,flip_agreement,hg]

theorem differs_at (hp : b.pos=mirror a.pos) (hd : b.dir=swap a.dir)
    (h : Opposite a b n) {i : Nat} (hi : i<n) :
    a.board (run a i).pos ≠ b.board (mirror (run a i).pos) := by
  obtain ⟨he,_,hg⟩ := mirrored hp hd (n:=i) (fun j hj => h j (by omega))
  intro eq
  apply h i hi
  unfold readColor
  rw [he]
  exact (hg _).mpr eq

def canonical (s : State) := normalize s.dir s.pos s

theorem canonical_pos (s : State) : (canonical s).pos = (0,0) := by
  change rotatePoint (inverseRotation s.dir) (addPoint (negPoint s.pos) s.pos)=(0,0)
  rw [show addPoint (negPoint s.pos) s.pos=(0,0) by
    apply Prod.ext <;> simp [addPoint,negPoint] <;> omega,rotatePoint_zero]

theorem canonical_dir (s : State) : (canonical s).dir = .north := by
  change rotateDir (inverseRotation s.dir) s.dir=.north
  simpa using rotateDir_inverse s.dir .north

theorem canonical_opposite (h : Opposite a b n) :
    Opposite (canonical a) (canonical b) n := by
  intro i hi
  simp only [canonical,normalize_readColor]
  exact h i hi

/-- A finite prefix only confines its observed query sites; there is no
    unconditional finite observation cutoff here. -/
theorem confined (h : Opposite a b n) {A B : List Point}
    (ha : ∀ p, (canonical a).board p=true → p∈A)
    (hb : ∀ p, (canonical b).board p=true → p∈B)
    {i : Nat} (hi : i<n) :
    (run (canonical a) i).pos ∈ A ++ B.map mirror := by
  have hn := differs_at (by rw [canonical_pos,canonical_pos,mirror];simp)
    (by rw [canonical_dir,canonical_dir];rfl) (canonical_opposite h) hi
  let p := (run (canonical a) i).pos
  change (canonical a).board p ≠ (canonical b).board (mirror p) at hn
  by_cases he : (canonical a).board p=true
  · exact List.mem_append.mpr (.inl (ha _ he))
  · have hg : (canonical b).board (mirror p)=true := by
      cases h₀ : (canonical a).board p <;> cases h₁ : (canonical b).board (mirror p) <;>
        simp_all only [Bool.false_eq_true,not_true_eq_false,not_false_eq_true]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hb _ hg,twice_mirror p⟩))

theorem common_read (ha : FiniteSupport a.board) (hb : FiniteSupport b.board) :
    ∃ i, readColor a i=readColor b i := by
  obtain ⟨A,hA⟩ := finiteSupport_normalize ha a.dir a.pos
  obtain ⟨B,hB⟩ := finiteSupport_normalize hb b.dir b.pos
  obtain ⟨i,hi⟩ := escapes_finite_set (canonical a) (A ++ B.map mirror)
  apply Classical.byContradiction
  intro neg
  have ho : Opposite a b (i+1) := fun j _ he => neg ⟨j,he⟩
  exact hi (confined ho hA hB (Nat.lt_succ_self i))

end LangtonsAnt.Ripple
