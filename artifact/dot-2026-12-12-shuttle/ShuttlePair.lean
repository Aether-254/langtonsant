import LangtonsAnt

/-!
# A reversible shuttle in five columns: the two-step rule

Rows are indexed in either vertical orientation. A vertical mirror
also complements the five colors, so one table suffices for both
sides. Row marks constrain only columns 0 through 4.
-/
namespace LangtonsAnt.Shuttle

abbrev Port := Fin 5
abbrev Ink := Port → Bool
abbrev Ray := Nat → Ink

def mask (m : Nat) : Ink := fun i => m.testBit i.val

def height (v : Bool) (y : Int) : Int := if v then -1-y else y

def aim (v u : Bool) : Direction := if u != v then .north else .south

def cell (v : Bool) (y : Int) (i : Port) : Point := (i.val,height v y)

def Mark (v : Bool) (B : Board) (y : Int) (r : Ink) :=
  ∀ i, B (cell v y i) = (r i != v)

def Inside (s : State) := 0 ≤ s.pos.1 ∧ s.pos.1 ≤ 4

def Walk (s t : State) (n : Nat) :=
  run s n = t ∧ ∀ k, k ≤ n → Inside (run s k)

theorem Walk.join {s t u : State} {n m : Nat} (a : Walk s t n) (b : Walk t u m) :
    Walk s u (n+m) := by
  refine ⟨by rw [run_add,a.1,b.1],?_⟩
  intro k hk
  by_cases h : k ≤ n
  · exact a.2 k h
  · rw [show k=n+(k-n) by omega,run_add,a.1]
    exact b.2 _ (by omega)

def Valid (u : Bool) (i : Port) (r : Ink) (w : Bool) (j : Port) (r' : Ink) : Prop :=
  let west := (r i == u)
  (j.val:Int) = (if west then (i.val:Int)-1 else (i.val:Int)+1) ∧
  (r j != west) = w ∧
  ∀ k, r' k = if k=i ∨ k=j then !(r k) else r k

instance (u : Bool) (i : Port) (r : Ink) (w : Bool) (j : Port) (r' : Ink) :
    Decidable (Valid u i r w j r') := by unfold Valid; infer_instance

theorem first (v u b : Bool) (y : Int) (i j : Port)
    (hx : (j.val:Int) = if b == u then (i.val:Int)-1 else (i.val:Int)+1) :
    turn (b != v) (aim v u) = (if b == u then .west else .east) ∧
    move (cell v y i) (turn (b != v) (aim v u)) = cell v y j := by
  cases v <;> cases u <;> cases b <;>
    simp [turn,aim,Direction.left,Direction.right,move,cell] at hx ⊢ <;> omega

theorem second (v west b w : Bool) (y : Int) (j : Port) (hw : (b != west)=w) :
    let d := turn (b != v) (if west then .west else .east)
    d = aim v w ∧ move (cell v y j) d = cell v (if w then y+1 else y-1) j := by
  subst w
  cases v <;> cases west <;> cases b <;>
    simp [turn,aim,Direction.left,Direction.right,move,cell,height] <;> omega

theorem mark_away {v : Bool} {B : Board} {y z : Int} {r : Ink} (h : Mark v B z r)
    (hz : z ≠ y) (i : Port) : Mark v (flip B (cell v y i)) z r := by
  intro k
  have hn : cell v z k ≠ cell v y i := by
    cases v <;> simp [cell,height] <;> omega
  rw [flip_other _ hn,h k]

theorem cell_iff (v : Bool) (y : Int) (i j : Port) : cell v y i = cell v y j ↔ i=j := by
  simp [cell,Fin.ext_iff];omega

theorem mark_change {v u w : Bool} {B : Board} {y : Int} {i j : Port} {r r' : Ink}
    (h : Mark v B y r) (hu : Valid u i r w j r') :
    Mark v (flip (flip B (cell v y i)) (cell v y j)) y r' := by
  have hx := hu.1
  have hij : i ≠ j := by intro he;subst j;split at hx <;> omega
  intro k
  rw [hu.2.2 k]
  by_cases hi : k=i
  · subst k
    simp [flip,cell_iff,hij,h i]
  by_cases hj : k=j
  · subst k
    simp [flip,cell_iff,hi,h j]
  · simp [flip,cell_iff,hi,hj,h k]

/-- One vertical arrival, two updates, and another vertical arrival. -/
theorem pair {v u w : Bool} {s : State} {y : Int} {i j : Port} {r r' : Ink}
    (hp : s.pos=cell v y i) (hd : s.dir=aim v u) (hm : Mark v s.board y r)
    (hu : Valid u i r w j r') :
    let t := run s 2
    Walk s t 2 ∧ t.pos=cell v (if w then y+1 else y-1) j ∧
      t.dir=aim v w ∧ Mark v t.board y r' ∧
      ∀ (z : Int) {q : Ink}, z ≠ y → Mark v s.board z q → Mark v t.board z q := by
  have hx := hu.1
  have hij : j ≠ i := by intro he;subst j;split at hx <;> omega
  have hne := mt (cell_iff v y j i).mp hij
  obtain ⟨hd₁,hp₁⟩ := first v u (r i) y i j hu.1
  have hd' : (step s).dir = (if r i == u then .west else .east) := by
    change turn (s.board s.pos) s.dir = _
    rw [hp,hd,hm i,hd₁]
  have hp' : (step s).pos = cell v y j := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,hm i,hp₁]
  have hb' : (step s).board = flip s.board (cell v y i) := congrArg (flip s.board) hp
  obtain ⟨hd₂,hp₂⟩ := second v (r i == u) (r j) w y j hu.2.1
  have hd'' : (run s 2).dir = aim v w := by
    change turn ((step s).board (step s).pos) (step s).dir = _
    rw [hp',hd',hb',flip_other _ hne,hm j,hd₂]
  have hp'' : (run s 2).pos = cell v (if w then y+1 else y-1) j := by
    change move (step s).pos (turn ((step s).board (step s).pos) (step s).dir) = _
    rw [hp',hd',hb',flip_other _ hne,hm j,hp₂]
  have hb'' : (run s 2).board = flip (flip s.board (cell v y i)) (cell v y j) := by
    change flip (step s).board (step s).pos = _
    rw [hp',hb']
  dsimp only
  refine ⟨⟨rfl,?_⟩,hp'',hd'',?_,?_⟩
  · intro k hk
    have hx : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hx with rfl|rfl|rfl
    · change Inside s
      simp [Inside,hp,cell];omega
    · change Inside (step s)
      simp [Inside,hp',cell];omega
    · simp only [Inside,hp'',cell]
      omega
  · rw [hb'']
    exact mark_change hm hu
  · intro z q hz h
    rw [hb'']
    exact mark_away (mark_away h hz i) hz j

end LangtonsAnt.Shuttle
