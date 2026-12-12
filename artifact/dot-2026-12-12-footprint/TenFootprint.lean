import TenWay
import TenCrossing

namespace LangtonsAnt.WidthTen

structure ReplaySummary where
  outcome : Outcome
  ticks : Nat
  maxX : Int
  deriving Repr

/-- Exact semantic first-stop trace with a measured furthest horizontal
coordinate, including the stopping location. A time-out is not success. -/
def footprint : Nat → Nat → Int → Int → Direction → ReplaySummary
  | 0, _, x, _, _ => ⟨.timeout,0,x⟩
  | f+1, b, x, y, d =>
    if y < 0 ∨ 10 < y then ⟨.wall,0,x⟩
    else if x < 0 then ⟨.west b y,0,x⟩
    else if y = 2 ∧ d = .east ∧ b >>> (11*x.toNat) = seedBits then ⟨.seed,0,x⟩
    else
      let j := 11*x.toNat + y.toNat
      let e := turn (b.testBit j) d
      let r := footprint f (b ^^^ 2^j) (x+dx e) (y+dy e) e
      ⟨r.outcome,r.ticks+1,max x r.maxX⟩

theorem footprint_refines (f b : Nat) (x y : Int) (d : Direction) :
    (footprint f b x y d).outcome = go f b x y d := by
  induction f generalizing b x y d with
  | zero => rfl
  | succ f ih =>
    by_cases h₁ : y < 0 ∨ 10 < y
    · simp only [footprint,go,ite_eq_left h₁]
    by_cases h₂ : x < 0
    · simp only [footprint,go,ite_eq_right h₁,ite_eq_left h₂]
    by_cases h₃ : y = 2 ∧ d = .east ∧ b >>> (11*x.toNat) = seedBits
    · simp only [footprint,go,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃]
    simp only [footprint,go,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ih]

/-- A terminal description in terms of the original board, including all
first-stop outcomes. For time-out the proof has no success content. -/
def Terminal (X B : Int) (s : State) : Outcome → Prop
  | .wall => weight s.pos < B ∨ B+10 < weight s.pos
  | .west z y => s.pos.1 < X ∧ weight s.pos-B=y ∧ CellMask X B s.board z
  | .seed => AtSeed B s
  | .timeout => True

private theorem footprint_move_x (p : Point) (d : Direction) :
    (move p d).1 = p.1 + dx d := by cases d <;> simp [move,dx] <;> omega
private theorem footprint_move_y (p : Point) (d : Direction) :
    weight (move p d) = weight p + dy d := by cases d <;> simp [move,dy,weight] <;> omega

theorem footprint_sound {X B : Int} {s : State} {b : Nat}
    (hb : CellMask X B s.board b) (f : Nat) :
    let r := footprint f b (s.pos.1-X) (weight s.pos-B) s.dir
    r.ticks ≤ f ∧ Terminal X B (run s r.ticks) r.outcome ∧
      (∀ j ≤ r.ticks, (run s j).pos.1-X ≤ r.maxX) ∧
      ∀ j < r.ticks, X ≤ (run s j).pos.1 := by
  induction f generalizing s b with
  | zero =>
    simp only [footprint,Terminal]
    exact ⟨by omega,trivial,fun j hj => by simpa only [show j=0 by omega, show run s 0 = s by rfl] using (Int.le_refl (s.pos.1-X)),fun j hj => by omega⟩
  | succ f ih =>
    by_cases hw : weight s.pos < B ∨ B+10 < weight s.pos
    · simp only [footprint,ite_eq_left (by omega : weight s.pos-B < 0 ∨ 10 < weight s.pos-B),
        Terminal]
      exact ⟨by omega,hw,fun j hj => by simpa only [show j=0 by omega, show run s 0 = s by rfl] using (Int.le_refl (s.pos.1-X)),fun j hj => by omega⟩
    have hw' : ¬ (weight s.pos-B < 0 ∨ 10 < weight s.pos-B) := by omega
    by_cases hx : s.pos.1 < X
    · simp only [footprint,ite_eq_right hw',ite_eq_left (by omega : s.pos.1-X<0),Terminal]
      exact ⟨by omega,⟨hx,rfl,hb⟩,fun j hj => by simpa only [show j=0 by omega, show run s 0 = s by rfl] using (Int.le_refl (s.pos.1-X)),fun j hj => by omega⟩
    have hx' : X ≤ s.pos.1 := by omega
    by_cases hs : AtSeed B s
    · have hc := (seed_iff hb hx').mpr hs
      simp only [footprint,ite_eq_right hw',ite_eq_right (by omega : ¬ s.pos.1-X<0),
        ite_eq_left hc,Terminal]
      exact ⟨by omega,hs,fun j hj => by simpa only [show j=0 by omega, show run s 0 = s by rfl] using (Int.le_refl (s.pos.1-X)),fun j hj => by omega⟩
    have hv := mt (seed_iff hb hx').mp hs
    simp only [footprint,ite_eq_right hw',ite_eq_right (by omega : ¬ s.pos.1-X<0),ite_eq_right hv]
    let i := 11*(s.pos.1-X).toNat + (weight s.pos-B).toNat
    let e := turn (b.testBit i) s.dir
    let t := step s
    have hread : s.board s.pos = b.testBit i := hb _ hx' (by omega) (by omega)
    have he : t.dir = e := by change turn (s.board s.pos) s.dir = e; rw [hread]
    have h₁ : t.pos.1-X = s.pos.1-X+dx e := by
      change (move s.pos t.dir).1-X = _
      rw [footprint_move_x,he]; omega
    have h₂ : weight t.pos-B = weight s.pos-B+dy e := by
      change weight (move s.pos t.dir)-B = _
      rw [footprint_move_y,he]; omega
    let r := footprint f (b ^^^ 2^i) (s.pos.1-X+dx e) (weight s.pos-B+dy e) e
    have hb' : CellMask X B t.board (b ^^^ 2^i) := hb.flip_at hx' (by omega) (by omega)
    have hh := ih hb'
    change let a := footprint f (b ^^^ 2^i) (t.pos.1-X) (weight t.pos-B) t.dir
      a.ticks ≤ f ∧ Terminal X B (run t a.ticks) a.outcome ∧
        (∀ j ≤ a.ticks, (run t j).pos.1-X ≤ a.maxX) ∧
        ∀ j < a.ticks, X ≤ (run t j).pos.1 at hh
    rw [h₁,h₂,he] at hh
    change r.ticks ≤ f ∧ Terminal X B (run t r.ticks) r.outcome ∧
      (∀ j ≤ r.ticks, (run t j).pos.1-X ≤ r.maxX) ∧
      ∀ j < r.ticks, X ≤ (run t j).pos.1 at hh
    change r.ticks+1 ≤ f+1 ∧ Terminal X B (run s (r.ticks+1)) r.outcome ∧
      (∀ j ≤ r.ticks+1, (run s j).pos.1-X ≤ max (s.pos.1-X) r.maxX) ∧
      ∀ j < r.ticks+1, X ≤ (run s j).pos.1
    have hr (j : Nat) : run t j = run s (j+1) := by
      simpa only [show run s 1 = t by rfl,Nat.add_comm] using (run_add s 1 j).symm
    refine ⟨by omega, (hr r.ticks) ▸ hh.2.1, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact Int.le_max_left _ _
      | succ j =>
        rw [← hr]
        exact Int.le_trans (hh.2.2.1 j (by omega)) (Int.le_max_right _ _)
    · intro j hj
      cases j with
      | zero => exact hx'
      | succ j =>
        rw [← hr]
        exact hh.2.2.2 j (by omega)

theorem footprint_transfer {D : Row → Prop} {X B : Int} {a A : Nat} {s : State} {r : Row}
    {N : Nat} (hr : D r) (hA : A.testBit a = true) (ha : a < 2048)
    (hc : ColMask X B s.board a) (hz : CellMask (X+1) B s.board r.z)
    (hx : s.pos.1 = X) (hd : s.dir.horizontal = true)
    (hs : Corridor s X B N) (hN : 2 ≤ N)
    (ht : transfer A r.l (weight s.pos-B) s.dir = true) :
    AtRow D X B (step (step s)) := by
  have hb (i : Nat) (hi : i ≤ 2) : B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+10 :=
    hs i (by omega) (by have := crossing_displacement s i; omega)
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ :=
    pair_step hc hz hx hd (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide))
  have hs' : B ≤ weight s.pos ∧ weight s.pos ≤ B+10 := hb 0 (by decide)
  obtain ⟨ha',hA'⟩ := transfer_sound ht hA ha (by omega) hv hg
  refine ⟨_,_,hr,ha',hc',hz',?_⟩
  rw [← hd'] at hx' hh hA'
  rw [← hy'] at hA'
  cases he : (step (step s)).dir <;> rw [he] at hh hx' hA'
  · contradiction
  · exact Or.inr ⟨hx',he,hA'⟩
  · contradiction
  · change (step (step s)).pos.1 = X + (-1) at hx'
    exact Or.inl ⟨hA',Or.inl (by omega)⟩

#print axioms footprint_refines
#print axioms footprint_sound

end LangtonsAnt.WidthTen
