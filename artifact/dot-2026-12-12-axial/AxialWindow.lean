import Symmetry

/-!
# An axial fresh-window obstruction

The same finite-mask method as WhiteBarrier (BP160–BP163), now for an
axis-aligned rectangle and a *finite prefix*. Nothing is assumed about the
vertical range to the west of this rectangle. Once a fresh 8×8 square is
crossed from west to east, the ant must have made a transverse excursion
outside its eight rows while visiting those eight columns. Rotating gives
the other three directions.

The closed family for one entry parity suffices: if needed, start the
seven-column test one column later, still inside the white square.
-/

namespace LangtonsAnt.AxialWindow

def dx : Direction → Int
  | .north | .south => 0
  | .east => 1
  | .west => -1

def dy : Direction → Int
  | .north => 1
  | .south => -1
  | .east | .west => 0

def idx (x y : Int) : Nat := 8 * x.toNat + y.toNat

/-- West returns are permitted only with a certified mask. Crossing the east
side or exhausting fuel always fails. -/
def check (good : Nat → Bool) : Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel+1, b, x, y, d =>
    if x < 0 then good b
    else if 7 ≤ x then false
    else if y < 0 ∨ 7 < y then true
    else
      let j := idx x y
      let e := turn (b.testBit j) d
      check good fuel (b ^^^ 2^j) (x + dx e) (y + dy e) e

inductive MaskTree where
  | leaf (masks : List Nat)
  | fork (sep : Nat) (left right : MaskTree)

def MaskTree.has (b : Nat) : MaskTree → Bool
  | .leaf ms => ms.contains b
  | .fork k l r => if b < k then l.has b else r.has b

def MaskTree.all (test : Nat → Bool) : MaskTree → Bool
  | .leaf ms => ms.all test
  | .fork _ l r => l.all test && r.all test

theorem MaskTree.all_fork {test : Nat → Bool} {l r : MaskTree} (k : Nat)
    (hl : l.all test = true) (hr : r.all test = true) :
    (MaskTree.fork k l r).all test = true := by
  rw [MaskTree.all, hl, hr]
  rfl

theorem MaskTree.of_all {test : Nat → Bool} {s : MaskTree} {b : Nat}
    (h : s.all test = true) (hb : s.has b = true) : test b = true := by
  induction s with
  | leaf ms =>
    simp only [MaskTree.all, List.all_eq_true] at h
    exact h b (by simpa [MaskTree.has] using hb)
  | fork k l r il ir =>
    rw [MaskTree.all, Bool.and_eq_true] at h
    rw [MaskTree.has] at hb
    split at hb
    · exact il h.1 hb
    · exact ir h.2 hb

def entryCheck (tree : MaskTree) (b : Nat) : Bool :=
  ([0,2,4,6] : List Int).all fun y => check (fun a => tree.has a) 96 b 0 y .east

def LaunchSafe (good : Nat → Bool) : Prop :=
  good 0 = true ∧ ∀ b, good b = true → ∀ y ∈ ([0,2,4,6] : List Int),
    ∃ fuel, check good fuel b 0 y .east = true

theorem launchSafe_of_tree {tree : MaskTree}
    (h0 : tree.has 0 = true) (hc : tree.all (entryCheck tree) = true) :
    LaunchSafe (fun a => tree.has a) := by
  refine ⟨h0, ?_⟩
  intro b hb y hy
  have he := MaskTree.of_all hc hb
  exact ⟨96, List.all_eq_true.mp he y hy⟩

def InWindow (X B : Int) (p : Point) : Prop :=
  X ≤ p.1 ∧ p.1 < X + 7 ∧ B ≤ p.2 ∧ p.2 ≤ B + 7

def Agree (X B : Int) (board : Board) (b : Nat) : Prop :=
  ∀ p, InWindow X B p → board p = b.testBit (idx (p.1-X) (p.2-B))

theorem idx_inj {X B : Int} {p q : Point}
    (hp : InWindow X B p) (hq : InWindow X B q)
    (he : idx (p.1-X) (p.2-B) = idx (q.1-X) (q.2-B)) : p = q := by
  simp only [InWindow, idx] at hp hq he
  apply Prod.ext <;> omega

theorem agree_flip {X B : Int} {board : Board} {b : Nat} {p : Point}
    (ha : Agree X B board b) (hp : InWindow X B p) :
    Agree X B (flip board p) (b ^^^ 2 ^ idx (p.1-X) (p.2-B)) := by
  intro q hq
  have he : idx (p.1-X) (p.2-B) = idx (q.1-X) (q.2-B) ↔ q = p :=
    ⟨fun h => (idx_inj hp hq h).symm, fun h => by rw [h]⟩
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← ha q hq]
  by_cases h : q = p
  · subst q; simp
  · simp [flip_other _ h, mt he.mp h]

theorem agree_left {X B : Int} {board : Board} {b : Nat} {p : Point}
    (ha : Agree X B board b) (hp : p.1 < X) :
    Agree X B (flip board p) b := by
  intro q hq
  have hne : q ≠ p := by intro h; subst q; have := hq.1; omega
  rw [flip_other _ hne, ha q hq]

def Inv (X B : Int) (good : Nat → Bool) (s : State) : Prop :=
  ∃ b fuel, Agree X B s.board b ∧
    check good fuel b (s.pos.1-X) (s.pos.2-B) s.dir = true

theorem inv_bound {X B : Int} {good : Nat → Bool} {s : State}
    (hinv : Inv X B good s) : s.pos.1 < X + 7 := by
  obtain ⟨b, fuel, _, hc⟩ := hinv
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    apply Classical.byContradiction; intro h
    rw [check, ite_eq_right (by omega), ite_eq_left (by omega)] at hc
    contradiction

theorem move_x (p : Point) (d : Direction) :
    (move p d).1 = p.1 + dx d := by
  cases d <;> simp [move, dx] <;> omega

theorem move_y (p : Point) (d : Direction) :
    (move p d).2 = p.2 + dy d := by
  cases d <;> simp [move, dy] <;> omega

theorem check_west {good : Nat → Bool} {x y : Int}
    {d : Direction} {b f : Nat} (h : check good f b x y d = true)
    (hx : x < 0) : good b = true := by
  cases f with
  | zero => contradiction
  | succ f => rwa [check, ite_eq_left hx] at h

theorem inv_step {X B : Int} {good : Nat → Bool} {s : State}
    (hc : LaunchSafe good) (hinv : Inv X B good s)
    (hy : X ≤ s.pos.1 → B ≤ s.pos.2 ∧ s.pos.2 ≤ B + 7)
    (hpar : (X+B+1)%2 = axisParity (step s)) :
    Inv X B good (step s) := by
  have hx := inv_bound hinv
  obtain ⟨b, fuel, ha, hcheck⟩ := hinv
  by_cases hleft : s.pos.1 < X
  · have hgood := check_west hcheck (by omega)
    have han : Agree X B (step s).board b := agree_left ha hleft
    by_cases hnew : (step s).pos.1 < X
    · exact ⟨b, 1, han, by rw [check, ite_eq_left (by omega)]; exact hgood⟩
    · have hcross : (step s).dir = .east ∧ (step s).pos.1 = X := by
        simp only [step, move_x] at hnew ⊢
        cases hd : turn (s.board s.pos) s.dir <;>
          rw [hd] at hnew <;> simp [dx] at hnew ⊢ <;> omega
      by_cases hout : (step s).pos.2-B < 0 ∨ 7 < (step s).pos.2-B
      · refine ⟨b,1,han,?_⟩
        rw [check, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hout]
      · have he : (step s).pos.2-B ∈ ([0,2,4,6] : List Int) := by
          rw [axisParity, hcross.1] at hpar
          simp only [Direction.horizontal, ↓reduceIte, weight, hcross.2] at hpar
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        obtain ⟨f,hf⟩ := hc.2 b hgood _ he
        exact ⟨b, f, han, by rw [hcross.1, hcross.2, Int.sub_self]; exact hf⟩
  · have hw : InWindow X B s.pos := ⟨by omega, hx, hy (by omega)⟩
    have hh := hy (by omega)
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [check, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hcheck
      refine ⟨_, fuel, agree_flip ha hw, ?_⟩
      simp only [step, move_x, move_y, ha s.pos hw]
      rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros; omega]
      rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros; omega]
      exact hcheck

/-- The seven-column barrier uses no bounds on y outside its columns.
The destination is not required to be in the strip either. -/
theorem prefix_barrier {X B : Int} {s : State} {good : Nat → Bool} {n : Nat}
    (hc : LaunchSafe good) (hwest : s.pos.1 < X)
    (hwhite : ∀ p, InWindow X B p → s.board p = false)
    (hpar : (X+B+1)%2 = axisParity s)
    (hstrip : ∀ t, t < n → X ≤ (run s t).pos.1 → (run s t).pos.1 < X+7 →
      B ≤ (run s t).pos.2 ∧ (run s t).pos.2 ≤ B+7) :
    (run s n).pos.1 < X+7 := by
  apply inv_bound (B := B) (good := good)
  induction n with
  | zero =>
    rw [run_zero]
    refine ⟨0,1,?_,?_⟩
    · intro p hp; simp [hwhite p hp]
    · rw [check, ite_eq_left (by omega)]
      exact hc.1
  | succ n ih =>
    have h := ih (fun t ht => hstrip t (by omega))
    apply inv_step hc h (fun ha => hstrip n (by omega) ha (inv_bound h))
    exact hpar.trans (axisParity_run s (n+1)).symm

/-- The unconditional finite crossing law for a white 8×8 square. -/
theorem square_excursion {X B : Int} {s : State} {good : Nat → Bool} {n : Nat}
    (hc : LaunchSafe good) (hwest : s.pos.1 < X)
    (hwhite : ∀ p : Point, X ≤ p.1 → p.1 < X+8 → B ≤ p.2 → p.2 < B+8 →
      s.board p = false)
    (heast : X+8 ≤ (run s n).pos.1) :
    ∃ t, t < n ∧ X ≤ (run s t).pos.1 ∧ (run s t).pos.1 < X+8 ∧
      ((run s t).pos.2 < B ∨ B+8 ≤ (run s t).pos.2) := by
  let A := if (X+B+1)%2 = axisParity s then X else X+1
  have ha : X ≤ A ∧ A ≤ X+1 ∧ (A+B+1)%2 = axisParity s := by
    have he : 0 ≤ axisParity s ∧ axisParity s < 2 := by unfold axisParity; omega
    unfold A
    split <;> omega
  apply Classical.byContradiction
  intro h
  suffices (run s n).pos.1 < A + 7 by omega
  apply prefix_barrier hc (by omega) _ ha.2.2
  · intro t ht hw he
    have : ¬ ((run s t).pos.2 < B ∨ B+8 ≤ (run s t).pos.2) :=
      fun hbad => h ⟨t,ht,by omega,by omega,hbad⟩
    omega
  · intro p hp
    unfold InWindow at hp
    exact hwhite p (by omega) (by omega) (by omega) (by omega)

private theorem white_east {s : State} (hs : FiniteSupport s.board) :
    ∃ X : Int, s.pos.1 < X ∧ ∀ p : Point, X ≤ p.1 → s.board p = false := by
  obtain ⟨cells, hcells⟩ := hs
  let levels := s.pos.1 :: cells.map Prod.fst
  have hn : levels ≠ [] := by simp [levels]
  refine ⟨levels.max hn + 1, ?_, ?_⟩
  · have : s.pos.1 ≤ levels.max hn := List.le_max_of_mem (by simp [levels])
    omega
  · intro p hp
    cases he : s.board p with
    | false => rfl
    | true =>
      have : p.1 ≤ levels.max hn := List.le_max_of_mem
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hcells p he, rfl⟩))
      omega

/-- Every fully crossed eight-column slab beyond the initial board support
requires a transverse range of at least eight, measured *inside that slab*. -/
theorem spread_of_crossing {good : Nat → Bool} (hc : LaunchSafe good)
    (s : State) (hf : FiniteSupport s.board) :
    ∃ A : Int, ∀ X : Int, A ≤ X → ∀ n, X+8 ≤ (run s n).pos.1 →
      ∃ i j, i < n ∧ j < n ∧ X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X+8 ∧
        X ≤ (run s j).pos.1 ∧ (run s j).pos.1 < X+8 ∧
        (run s i).pos.2 + 8 ≤ (run s j).pos.2 := by
  obtain ⟨A,hA,hw⟩ := white_east hf
  refine ⟨A, ?_⟩
  intro X hx n hn
  have pick (B : Int) := square_excursion (X := X) (B := B) hc (by omega)
    (fun p xp _ _ _ => hw p (by omega)) hn
  let times := (List.range n).filter
    (fun t => decide (X ≤ (run s t).pos.1 ∧ (run s t).pos.1 < X+8))
  let heights := times.map (fun t => (run s t).pos.2)
  have hm (t : Nat) : t ∈ times ↔ t < n ∧ X ≤ (run s t).pos.1 ∧ (run s t).pos.1 < X+8 := by
    simp [times]
  obtain ⟨t,ht,hl,hr,_⟩ := pick 0
  have hne : heights ≠ [] := List.ne_nil_of_mem
    (List.mem_map.mpr ⟨t,(hm t).mpr ⟨ht,hl,hr⟩,rfl⟩)
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (List.min_mem hne)
  obtain ⟨j,hj,hjl,hjr,hb⟩ := pick (heights.min hne)
  obtain ⟨hi,hil,hir⟩ := (hm i).mp hi
  have : heights.min hne ≤ (run s j).pos.2 := List.min_le_of_mem
    (List.mem_map.mpr ⟨j,(hm j).mpr ⟨hj,hjl,hjr⟩,rfl⟩)
  exact ⟨i,j,hi,hj,hil,hir,hjl,hjr,by omega⟩

private theorem east_bound {good : Nat → Bool} (hc : LaunchSafe good)
    (s : State) (hf : FiniteSupport s.board) (B : Int)
    (hy : ∀ t, B ≤ (run s t).pos.2 ∧ (run s t).pos.2 < B+8) :
    ∃ X : Int, ∀ t, (run s t).pos.1 < X := by
  obtain ⟨X,hX,hw⟩ := white_east hf
  refine ⟨X+8, ?_⟩
  intro t
  apply Classical.byContradiction; intro h
  obtain ⟨i,_,_,_,hb⟩ := square_excursion (X := X) (B := B) (n := t) hc hX
    (fun p hp _ _ _ => hw p hp) (by omega)
  have := hy i
  omega

/-- Arbitrarily late escape; not asserted to be permanent. -/
theorem leaves_rows {good : Nat → Bool} (hc : LaunchSafe good)
    (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T ≤ n ∧ ((run s n).pos.2 < B ∨ B + 8 ≤ (run s n).pos.2) := by
  apply Classical.byContradiction; intro h
  let u := run s T
  have hf' : FiniteSupport u.board := finiteSupport_run s hf T
  have hy : ∀ t, B ≤ (run u t).pos.2 ∧ (run u t).pos.2 < B+8 := by
    intro t
    have ht : ¬ ((run s (T+t)).pos.2 < B ∨ B + 8 ≤ (run s (T+t)).pos.2) :=
      fun he => h ⟨T+t,by omega,he⟩
    rw [run_add] at ht
    unfold u
    omega
  obtain ⟨E,hE⟩ := east_bound hc u hf' B hy
  obtain ⟨W,hW⟩ := east_bound hc (rotateState .south u)
    (finiteSupport_rotate hf' .south) (-B-7) (by
      intro t
      rw [rotate_run]
      simp only [rotateState,rotatePoint]
      have := hy t
      omega)
  let cells := (List.range (E+W).toNat).flatMap fun (i : Nat) =>
    (List.range 8).map fun (j : Nat) => ((i:Int)-W,B+(j:Int))
  obtain ⟨t,hn⟩ := escapes_finite_set u cells
  apply hn
  have he := hE t
  have hw := hW t
  rw [rotate_run] at hw
  simp only [rotateState,rotatePoint] at hw
  have := hy t
  apply List.mem_flatMap.mpr
  refine ⟨((run u t).pos.1+W).toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨((run u t).pos.2-B).toNat,List.mem_range.mpr (by omega),by
    apply Prod.ext <;> simp only <;> omega⟩

theorem leaves_columns {good : Nat → Bool} (hc : LaunchSafe good)
    (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T ≤ n ∧ ((run s n).pos.1 < B ∨ B + 8 ≤ (run s n).pos.1) := by
  obtain ⟨n,hn,h⟩ := leaves_rows hc (rotateState .west s)
    (finiteSupport_rotate hf .west) B T
  rw [rotate_run] at h
  exact ⟨n,hn,h⟩

end LangtonsAnt.AxialWindow
