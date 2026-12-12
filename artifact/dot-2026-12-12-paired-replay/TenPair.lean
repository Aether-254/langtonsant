import TenFrontier

namespace LangtonsAnt.WidthTen

def pairStep (a : Nat) (y : Int) (d : Direction) : Nat × Int × Direction :=
  let u := turn (a.testBit y.toNat) d
  let v := y + dy u
  let e := turn (a.testBit v.toNat) u
  (a ^^^ 2^y.toNat ^^^ 2^v.toNat, v + dy e, e)

def ColMask (X B : Int) (q : Board) (a : Nat) : Prop :=
  ∀ p : Point, p.1 = X → B ≤ weight p → weight p ≤ B+10 →
    q p = a.testBit (weight p-B).toNat

theorem ColMask.flip_here {X B : Int} {q : Board} {a : Nat} {p : Point}
    (h : ColMask X B q a) (hx : p.1 = X)
    (hl : B ≤ weight p) (hu : weight p ≤ B+10) :
    ColMask X B (flip q p) (a ^^^ 2^(weight p-B).toNat) := by
  intro r hr hlo hhi
  rw [Nat.testBit_xor,Nat.testBit_two_pow,← h r hr hlo hhi]
  by_cases he : r = p
  · subst r
    simp
  · have hn : (weight p-B).toNat ≠ (weight r-B).toNat := by
      intro e
      apply he
      unfold weight at *
      apply Prod.ext <;> omega
    simp [flip_other _ he,hn]

private theorem pair_move_x (p : Point) (d : Direction) :
    (move p d).1 = p.1 + dx d := by
  cases d <;> simp [move,dx] <;> omega

private theorem pair_move_weight (p : Point) (d : Direction) :
    weight (move p d) = weight p + dy d := by
  cases d <;> simp [move,dy,weight] <;> omega

private theorem vertical_turn {d : Direction} (c : Bool) (h : d.horizontal = true) :
    (turn c d).horizontal = false ∧ dx (turn c d) = 0 ∧
      (dy (turn c d) = -1 ∨ dy (turn c d) = 1) := by
  cases d <;> cases c <;> simp [turn,Direction.horizontal,Direction.left,Direction.right,dx,dy] at *

private theorem horizontal_turn {d : Direction} (c : Bool) (h : d.horizontal = false) :
    (turn c d).horizontal = true := by
  cases d <;> cases c <;> simp [turn,Direction.horizontal,Direction.left,Direction.right] at *

/-- The two substeps read distinct cells of the same column. The intermediate
read needs its own wall guard; the final horizontal move leaves the suffix
board intact, even if it moves east into the suffix. -/
theorem pair_step {X B : Int} {s : State} {a z : Nat}
    (ha : ColMask X B s.board a) (hz : CellMask (X+1) B s.board z)
    (hx : s.pos.1 = X) (hd : s.dir.horizontal = true)
    (h₀ : B ≤ weight s.pos ∧ weight s.pos ≤ B+10)
    (h₁ : B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+10)
    (h₂ : B ≤ weight (step (step s)).pos ∧ weight (step (step s)).pos ≤ B+10) :
    let y := weight s.pos-B
    let v := y + dy (turn (a.testBit y.toNat) s.dir)
    let r := pairStep a y s.dir
    let t := step (step s)
    (0 ≤ v ∧ v ≤ 10) ∧
    ColMask X B t.board r.1 ∧ t.pos.1 = X+dx r.2.2 ∧
    weight t.pos-B = r.2.1 ∧ t.dir = r.2.2 ∧ r.2.2.horizontal = true ∧
    CellMask (X+1) B t.board z ∧ (0 ≤ r.2.1 ∧ r.2.1 ≤ 10) := by
  let y := weight s.pos-B
  let u := turn (a.testBit y.toNat) s.dir
  let v := y + dy u
  let e := turn (a.testBit v.toNat) u
  let s' := step s
  let t := step s'
  have hu : s'.dir = u := by
    change turn (s.board s.pos) s.dir = u
    rw [ha s.pos hx h₀.1 h₀.2]
  obtain ⟨huv,hux,huy⟩ := vertical_turn (a.testBit y.toNat) hd
  have hx₁ : s'.pos.1 = X := by
    change (move s.pos s'.dir).1 = X
    rw [pair_move_x,hu,hux,hx,Int.add_zero]
  have hy₁ : weight s'.pos-B = v := by
    change weight (move s.pos s'.dir)-B = v
    rw [pair_move_weight,hu]
    dsimp [v,y]
    omega
  have huy' : dy u = -1 ∨ dy u = 1 := huy
  have hne : s'.pos ≠ s.pos := by
    intro h
    rw [h] at hy₁
    change weight s.pos - B = weight s.pos - B + dy u at hy₁
    rcases huy' with h | h <;> omega
  have hr : s'.board s'.pos = a.testBit v.toNat := by
    change flip s.board s.pos s'.pos = _
    rw [flip_other _ hne,ha _ hx₁ h₁.1 h₁.2,hy₁]
  have he : t.dir = e := by
    change turn (s'.board s'.pos) s'.dir = e
    rw [hr,hu]
  have hp : t.pos.1 = X+dx e := by
    change (move s'.pos t.dir).1 = _
    rw [pair_move_x,he,hx₁]
  have hy₂ : weight t.pos-B = v+dy e := by
    change weight (move s'.pos t.dir)-B = _
    rw [pair_move_weight,he]
    omega
  have ha₁ : ColMask X B s'.board (a ^^^ 2^y.toNat) := ha.flip_here hx h₀.1 h₀.2
  have ha₂ := ha₁.flip_here hx₁ h₁.1 h₁.2
  rw [hy₁] at ha₂
  have hz₁ : CellMask (X+1) B s'.board z := hz.west (by omega)
  have hz₂ : CellMask (X+1) B t.board z := hz₁.west (by omega)
  change (0 ≤ v ∧ v ≤ 10) ∧
    ColMask X B t.board (a ^^^ 2^y.toNat ^^^ 2^v.toNat) ∧ t.pos.1 = X+dx e ∧
    weight t.pos-B = v+dy e ∧ t.dir = e ∧ e.horizontal = true ∧
    CellMask (X+1) B t.board z ∧ (0 ≤ v+dy e ∧ v+dy e ≤ 10)
  change B ≤ weight s'.pos ∧ weight s'.pos ≤ B+10 at h₁
  change B ≤ weight t.pos ∧ weight t.pos ≤ B+10 at h₂
  exact ⟨⟨by omega,by omega⟩,ha₂,hp,hy₂,he,horizontal_turn _ huv,hz₂,by omega,by omega⟩

/-- The first eleven bits and the eastern suffix describe independent
portions of the half-strip. -/
theorem CellMask.splitColumn {X B : Int} {q : Board} {b : Nat}
    (h : CellMask X B q b) :
    ColMask X B q (b % 2^11) ∧ CellMask (X+1) B q (b >>> 11) := by
  constructor
  · intro p hp hl hu
    rw [h _ (by omega) hl hu, show (p.1-X).toNat = 0 by omega]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.testBit_mod_two_pow]
    have hi : (weight p-B).toNat < 11 := by omega
    simp [hi]
  · have hx : X ≤ X+1 := by omega
    have he := h.shift hx
    rw [show 11*(X+1-X).toNat=11 by omega] at he
    exact he

/-- Glue a column to a suffix. The size bound rules out overlap between
the lower column bits and the eastern suffix bits. -/
theorem ColMask.join {X B : Int} {q : Board} {a z : Nat}
    (ha : ColMask X B q a) (hz : CellMask (X+1) B q z) (hcap : a < 2^11) :
    CellMask X B q (2^11*z+a) := by
  intro p hx hlo hhi
  rw [Nat.testBit_two_pow_mul_add z hcap]
  by_cases h : p.1 = X
  · have hz0 : (p.1-X).toNat = 0 := by omega
    have hc : (weight p-B).toNat < 11 := by omega
    simp only [hz0,Nat.mul_zero,Nat.zero_add,ite_eq_left hc]
    exact ha p h hlo hhi
  · have hx' : X+1 ≤ p.1 := by omega
    have hidx : 11 ≤ 11*(p.1-X).toNat + (weight p-B).toNat := by omega
    rw [ite_eq_right (by omega : ¬ _ < 11)]
    rw [hz p hx' hlo hhi]
    congr 1
    omega

#print axioms ColMask.flip_here
#print axioms pair_step
#print axioms CellMask.splitColumn
#print axioms ColMask.join

end LangtonsAnt.WidthTen
