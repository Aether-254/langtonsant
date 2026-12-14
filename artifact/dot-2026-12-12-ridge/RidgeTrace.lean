import RidgeTape
import TraceHull

/-!
# From a genuine same-pose return to a tape

Only positions and headings are glued across the seam. Board values
are glued at a site precisely when it has been restored.
-/
namespace LangtonsAnt.Ridge

def positive : Direction → Bool
  | .north | .east => true
  | .south | .west => false

def bead (s : State) : Bead :=
  let i := positive s.dir
  let j := !positive (step s).dir
  if s.dir.horizontal then ⟨s.pos,i,j⟩ else ⟨s.pos,j,i⟩

@[simp] theorem bead_pos (s : State) : (bead s).pos=s.pos := by
  unfold bead;split <;> rfl

theorem bead_tag (s : State) :
    (bead s).tag = if s.dir.horizontal then !s.board s.pos else s.board s.pos := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;> simp [bead,Bead.tag,step,hd,hc,
    Direction.horizontal,positive,turn,Direction.left,Direction.right]

theorem bead_prev (s : State) (p : Point) (hp : move p s.dir=s.pos) :
    p=adj s.pos s.dir.horizontal ((bead s).port s.dir.horizontal) := by
  have he : (bead s).port s.dir.horizontal = positive s.dir := by
    unfold bead
    cases h : s.dir.horizontal <;> rfl
  rw [he,← hp]
  cases s.dir <;> apply Prod.ext <;> simp [adj,move,positive,Direction.horizontal] <;> omega

theorem bead_next (s : State) :
    (step s).pos=adj s.pos (!s.dir.horizontal) ((bead s).port (!s.dir.horizontal)) := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [bead,Bead.port,step,hd,hc,Direction.horizontal,positive,turn,Direction.left,
      Direction.right,adj,move] <;> omega

def axis (s : State) (p : Point) := decide (weight p % 2 ≠ axisParity s)

theorem axis_adj (s : State) (p : Point) (h a : Bool) : axis s (adj p h a) = !axis s p := by
  have hb : 0 ≤ axisParity s ∧ axisParity s < 2 := by unfold axisParity;omega
  have hd : weight (adj p h a) % 2 ≠ weight p % 2 := by
    cases h <;> cases a
    · change (p.1 + (p.2 + 1)) % 2 ≠ (p.1+p.2)%2;omega
    · change (p.1 + (p.2 + -1)) % 2 ≠ (p.1+p.2)%2;omega
    · change (p.1 + 1 + p.2) % 2 ≠ (p.1+p.2)%2;omega
    · change (p.1 + -1 + p.2) % 2 ≠ (p.1+p.2)%2;omega
  by_cases hp : weight p % 2 = axisParity s
  · have hh : weight (adj p h a) % 2 ≠ axisParity s := by omega
    simp [axis,hp,hh]
  · have hh : weight (adj p h a) % 2 = axisParity s := by omega
    simp [axis,hp,hh]

theorem axis_run (s : State) (i : Nat) : axis s (run s i).pos = (run s i).dir.horizontal := by
  have ht := axisParity_run s i
  unfold axis
  unfold axisParity at ht ⊢
  cases hd : (run s i).dir.horizontal <;> simp [hd] at ht ⊢ <;> omega

structure Return where
  s : State
  n : Nat
  pos : 0 < n
  head : (run s n).pos=s.pos
  dir : (run s n).dir=s.dir

namespace Return
variable (R : Return)

def index (i : Int) := (i % (R.n : Int)).toNat
def state (i : Int) := run R.s (R.index i)

theorem bounds (i : Int) : (R.index i : Int) = i%R.n ∧ R.index i < R.n := by
  have hn : 0 < (R.n : Int) := by have := R.pos;omega
  have hi := Int.emod_nonneg i (Int.ne_of_gt hn)
  have ht := Int.emod_lt_of_pos i hn
  unfold index
  omega

theorem state_nat {i : Nat} (hi : i<R.n) : R.state i = run R.s i := by
  unfold state index
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

theorem index_step (i : Int) :
    R.index (i+1) = R.index i + 1 ∨ (R.index (i+1)=0 ∧ R.index i+1=R.n) := by
  obtain ⟨hi,ht⟩ := R.bounds i
  have hn := (R.bounds (i+1)).1
  have he : (i+1)%(R.n:Int) = ((R.index i:Int)+1)%(R.n:Int) := by
    rw [Int.add_emod,Int.add_emod (R.index i : Int),hi,Int.emod_emod]
  by_cases hh : R.index i + 1 = R.n
  · rw [show (R.index i:Int)+1 = R.n by omega,Int.emod_self] at he
    omega
  · rw [Int.emod_eq_of_lt (a := (R.index i:Int)+1) (by omega) (by omega)] at he
    omega

theorem forward (i : Int) :
    (R.state (i+1)).pos = (step (R.state i)).pos ∧
    (R.state (i+1)).dir = (step (R.state i)).dir := by
  unfold state
  rw [← run_succ]
  rcases R.index_step i with he|⟨he,hf⟩
  · rw [he];exact ⟨rfl,rfl⟩
  · rw [he,hf,run_zero,R.head,R.dir];exact ⟨rfl,rfl⟩

theorem keep {p : Point} (h : R.s.board p=(run R.s R.n).board p) (i : Int) :
    (R.state (i+1)).board p=(step (R.state i)).board p := by
  unfold state
  rw [← run_succ]
  rcases R.index_step i with he|⟨he,hf⟩
  · rw [he]
  · rw [he,hf,run_zero];exact h

theorem neighbor (i : Int) (h : Bool) :
    (bead (R.state (i+hop h (axis R.s (bead (R.state i)).pos)))).pos =
      adj (bead (R.state i)).pos h ((bead (R.state i)).port h) := by
  have ha : axis R.s (R.state i).pos=(R.state i).dir.horizontal := axis_run _ _
  rw [bead_pos,bead_pos,ha]
  by_cases he : h = (R.state i).dir.horizontal
  · rw [he,hop,ite_eq_left rfl]
    apply bead_prev
    obtain ⟨hp,hd⟩ := R.forward (i+ -1)
    rw [show i+ -1+1=i by omega] at hp hd
    rw [hp,hd]
    rfl
  · have ht : h = !(R.state i).dir.horizontal := by
      cases h <;> cases hd : (R.state i).dir.horizontal <;> simp_all
    rw [hop,ite_eq_right he,(R.forward i).1,ht]
    exact bead_next _

theorem tag_iff {i j : Int} {p : Point}
    (hi : (R.state i).pos=p) (hj : (R.state j).pos=p) :
    (bead (R.state i)).tag=(bead (R.state j)).tag ↔
      (R.state i).board p=(R.state j).board p := by
  have ha : (R.state i).dir.horizontal=(R.state j).dir.horizontal :=
    same_cell_same_axis R.s (hi.trans hj.symm)
  rw [bead_tag,bead_tag,ha,hi,hj]
  cases (R.state j).dir.horizontal <;> simp

theorem single {p : Point}
    (ht : ∀ i j, (bead (R.state i)).pos=p → (bead (R.state j)).pos=p →
      (bead (R.state i)).tag=(bead (R.state j)).tag) (i j : Int)
    (hi : (bead (R.state i)).pos=p) (hj : (bead (R.state j)).pos=p) :
    i%R.n=j%R.n := by
  rw [bead_pos] at hi hj
  have hc (k : Nat) (hk : k<R.n) (hp : (run R.s k).pos=p) :
      (run R.s k).board p=(R.state i).board p := by
    rw [← R.state_nat hk] at hp ⊢
    exact (R.tag_iff hp hi).mp (ht _ _ (by rwa [bead_pos]) (by rwa [bead_pos]))
  rcases TraceHull.fixed_read R.s R.n p _ hc with he|⟨_,_,k,_,_,hu⟩
  · exact False.elim (he _ (R.bounds i).2 hi)
  · rw [← (R.bounds i).1,← (R.bounds j).1,← hu _ (R.bounds i).2 hi,← hu _ (R.bounds j).2 hj]

def tape : Tape where
  n := R.n
  positive := by have := R.pos;omega
  read := fun i => bead (R.state i)
  axis := axis R.s
  parity := axis_adj R.s
  period := by intro i j he;unfold state index;rw [he]
  neighbor := R.neighbor
  single := R.single

theorem at_iff (p : Point) (i : Int) : R.tape.At p i ↔ (R.state i).pos=p := by
  change (bead (R.state i)).pos=p ↔ _
  rw [bead_pos]

theorem restored {p : Point} (h : R.s.board p=(run R.s R.n).board p) :
    R.tape.Restored p := by
  intro i j hl he
  obtain ⟨hij,ha,hb,hu⟩ := hl
  have hi := (R.at_iff _ _).mp ha
  have hj := (R.at_iff _ _).mp hb
  have hh (m : Nat) (hm : i+1+m ≤ j) : (R.state (i+1+m)).board p = !(R.state i).board p := by
    induction m with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero,R.keep h]
      change flip (R.state i).board (R.state i).pos p = _
      rw [hi,flip_same]
    | succ m ih =>
      have hn : (R.state (i+1+m)).pos≠p := fun eq =>
        hu _ (by omega : i<i+1+m) (by omega) ((R.at_iff _ _).mpr eq)
      rw [Int.natCast_succ,← Int.add_assoc,R.keep h]
      change flip (R.state (i+1+m)).board (R.state (i+1+m)).pos p = _
      rw [flip_other _ (Ne.symm hn),ih (by omega)]
  have hb := hh (j-i-1).toNat (by omega)
  rw [show i+1+((j-i-1).toNat:Int)=j by omega,← (R.tag_iff hi hj).mp he] at hb
  cases hx : (R.state i).board p <;> simp [hx] at hb

end Return
end LangtonsAnt.Ridge
