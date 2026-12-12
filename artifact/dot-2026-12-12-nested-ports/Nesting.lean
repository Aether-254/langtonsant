import TightRecordPorts

/-!
# Projecting a finite corner certificate to a smaller one

A checker tracks a diagonal triangle west of the record X. On a north
exit we may either retain the current table or discharge the remainder
of the run by projecting the board to a smaller, already certified
triangle. The projection is checked on every retained cell. No assertion
about the ant's motion outside the triangle is needed.
-/

namespace LangtonsAnt.WhiteBarrier.RecordCorner.Nested

def zone (n : Nat) (X B : Int) (p : Point) : Prop :=
  p.1 < X ∧ B ≤ weight p ∧ weight p-B ≤ p.1-X+n

def mark (X B : Int) (p : Point) : Nat := idx (-(p.1-X)-1) (weight p-B)

def agree (n : Nat) (X B : Int) (board : Board) (b : Nat) : Prop :=
  ∀ p, zone n X B p → board p = b.testBit (mark X B p)

def retains (n mask : Nat) : Prop :=
  ∀ i j : Fin n, i.val + j.val < n → mask.testBit (16*i.val+j.val) = true

private theorem project {n mask b : Nat} {X B : Int} {a : Board}
    (hr : retains n mask) (ha : agree (n+1) X B a b) :
    agree n X B a (b &&& mask) := by
  intro p hp
  have hx : p.1 < X := hp.1
  have hy := hp.2.1
  have hz := hp.2.2
  have hr' := hr ⟨(-(p.1-X)-1).toNat,by omega⟩ ⟨(weight p-B).toNat,by omega⟩ (by dsimp;omega)
  change mask.testBit (mark X B p) = true at hr'
  rw [Nat.testBit_and,hr',Bool.and_true]
  exact ha p ⟨hx,hy,by omega⟩

private theorem flip_agree {n : Nat} {X B : Int} {a : Board} {b : Nat} {p : Point}
    (hn : n ≤ 16) (ha : agree n X B a b) (hp : zone n X B p) :
    agree n X B (flip a p) (b ^^^ 2 ^ mark X B p) := by
  intro q hq
  rw [Nat.testBit_xor,Nat.testBit_two_pow,← ha q hq]
  by_cases he : q = p
  · subst q; simp
  · have hm : mark X B p ≠ mark X B q := by
      intro heq
      apply he
      simp only [zone,mark,idx,weight] at hp hq heq
      apply Prod.ext <;> omega
    simp [flip_other _ he,hm]

def check (n : Nat) (good : Nat → Bool) :
    Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel+1, b, x, h, d =>
    if h < 0 then true
    else if 0 ≤ x then decide (6 ≤ h)
    else if x + n < h then good b
    else
      let j := idx (-x-1) h
      let e := turn (b.testBit j) d
      check n good fuel (b ^^^ 2^j) (x + dx e) (h + dy e) e

def accept (mask : Nat) (small big : MaskTree) (b : Nat) : Bool :=
  big.has b || small.has (b &&& mask)

def passes (n mask fuel : Nat) (heights : List Int) (small big : MaskTree) (b : Nat) : Bool :=
  heights.all fun h => check n (accept mask small big) fuel b (h-n) h .south

def covered (n : Nat) (hs : List Int) : Prop :=
  ∀ h : Int, 0 ≤ h → h < n → h%2 = 1 → h ∈ hs

def blocks (n : Nat) (m : MaskTree) : Prop :=
  ∀ {s : State} {X B : Int} {b : Nat}, (B+1)%2 = axisParity s →
    s.pos.1 < X → s.pos.1-X+n < weight s.pos-B →
    agree n X B s.board b → m.has b = true →
    ∀ t, First s false X t → (∀ j, j ≤ t → B ≤ weight (run s j).pos) →
      6 ≤ weight (run s t).pos-B

theorem empty_blocks (n : Nat) : blocks n (.leaf []) := by
  intro s X B b _ _ _ _ hb
  contradiction

private theorem outside_step {n f : Nat} {hs : List Int} {g : Nat → Bool}
    {s : State} {X B : Int} {b : Nat}
    (hn : 6 ≤ n) (hcover : covered n hs)
    (ha : (B+1)%2 = axisParity s)
    (hx : s.pos.1 < X) (hfar : s.pos.1-X+n < weight s.pos-B)
    (hy : B ≤ weight (step s).pos)
    (hag : agree n X B s.board b) (hg : g b = true)
    (hstart : ∀ h ∈ hs, check n g f b (h-n) h .south = true) :
    ∃ j, agree n X B (step s).board b ∧
      check n g j b ((step s).pos.1-X) (weight (step s).pos-B) (step s).dir = true := by
  have hsame : agree n X B (step s).board b := by
    intro p hp
    have hne : p ≠ s.pos := by intro he; rw [he] at hp; have := hp.2.2; omega
    change flip s.board s.pos p = _
    rw [flip_other _ hne]
    exact hag _ hp
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  have hk : (step s).pos.1 = s.pos.1 + dx (step s).dir := by rw [hm,move_x]
  have hw : weight (step s).pos = weight s.pos + dy (step s).dir := by rw [hm,move_y]
  have hineq : -1 ≤ dy (step s).dir - dx (step s).dir := by cases (step s).dir <;> decide
  by_cases hfar' : (step s).pos.1-X+n < weight (step s).pos-B
  · refine ⟨1,hsame,?_⟩
    rw [check,ite_eq_right (by omega)]
    split
    · exact decide_eq_true (by omega)
    · exact hg
  · have hd : (step s).dir = .south := by
      have h : dy (step s).dir - dx (step s).dir = -1 := by omega
      cases hv : (step s).dir <;> rw [hv] at h <;> first | rfl | contradiction
    rw [hd,show dx .south = 0 by rfl] at hk
    rw [hd,show dy .south = -1 by rfl] at hw
    have hax := ha.trans (axisParity_step s).symm
    unfold axisParity at hax
    rw [hd] at hax
    simp only [Direction.horizontal,Bool.false_eq_true,↓reduceIte,Int.add_zero] at hax
    refine ⟨f,hsame,?_⟩
    rw [hd,show (step s).pos.1-X = weight (step s).pos-B-n by omega]
    exact hstart _ (hcover _ (by omega) (by omega) (by omega))

/-- The main soundness lemma. At most one smaller window is needed per
exit. Transitivity of the theorem allows a stack of arbitrary depth. -/
theorem extend {n mask f : Nat} {hs : List Int} {small big : MaskTree}
    (hmin : 6 ≤ n+1) (hmax : n+1 ≤ 16)
    (hkeep : retains n mask)
    (hcover : covered (n+1) hs)
    (hprev : blocks n small)
    (hpass : big.all (passes (n+1) mask f hs small big) = true) :
    blocks (n+1) big := by
  intro s X B b ha hx hfar hag hb
  let g := accept mask small big
  have aux (t : Nat) (u : State) (b fuel : Nat) (ha : (B+1)%2 = axisParity u)
      (hag : agree (n+1) X B u.board b)
      (hcheck : check (n+1) g fuel b (u.pos.1-X) (weight u.pos-B) u.dir = true)
      (ht : First u false X t) (hy : ∀ j, j ≤ t → B ≤ weight (run u j).pos) :
      6 ≤ weight (run u t).pos-B := by
    induction t generalizing u b fuel with
    | zero =>
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        have hline : u.pos.1 = X := ht.1
        have hbnd : B ≤ weight u.pos := hy 0 (by omega)
        rw [check, ite_eq_right (by omega), ite_eq_left (by omega)] at hcheck
        exact of_decide_eq_true hcheck
    | succ t ih =>
      have hx' : u.pos.1 < X := ht.2 0 (by omega)
      have h0 : B ≤ weight u.pos := hy 0 (by omega)
      have h1 : B ≤ weight (step u).pos := hy 1 (by omega)
      have hrun (j : Nat) : run (step u) j = run u (j+1) := by
        rw [Nat.add_comm j 1,run_add]; rfl
      have htf : First (step u) false X t :=
        ⟨by rw [hrun]; exact ht.1, fun j hj => by rw [hrun]; exact ht.2 _ (by omega)⟩
      have hyf : ∀ j, j ≤ t → B ≤ weight (run (step u) j).pos :=
        fun j hj => by rw [hrun]; exact hy _ (by omega)
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        rw [check, ite_eq_right (by omega), ite_eq_right (by omega)] at hcheck
        by_cases hfar' : u.pos.1-X+((n+1 : Nat) : Int) < weight u.pos-B
        · rw [ite_eq_left hfar'] at hcheck
          have his := Bool.or_eq_true_iff.mp (show big.has b || small.has (b &&& mask) from hcheck)
          rcases his with hbig | hsmall
          · have hstart := MaskTree.of_all hpass hbig
            simp only [passes,List.all_eq_true] at hstart
            obtain ⟨k,hag',hk⟩ := outside_step hmin hcover ha hx' hfar' h1 hag hcheck hstart
            rw [← hrun]
            exact ih (step u) b k (ha.trans (axisParity_step u).symm) hag' hk htf hyf
          · exact hprev ha hx' (by omega) (project hkeep hag) hsmall _ ht hy
        · rw [ite_eq_right hfar'] at hcheck
          have hp : zone (n+1) X B u.pos := ⟨hx',h0,by omega⟩
          rw [← hrun]
          refine ih (step u) _ fuel (ha.trans (axisParity_step u).symm)
            (flip_agree hmax hag hp) ?_ htf hyf
          simp only [step,move_x,move_y,hag _ hp,mark]
          rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros;omega]
          rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros;omega]
          exact hcheck
  intro t ht hy
  have h0 : B ≤ weight s.pos := hy 0 (by omega)
  refine aux t s b 1 ha hag ?_ ht hy
  rw [check,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hfar]
  simp [g,accept,hb]

end LangtonsAnt.WhiteBarrier.RecordCorner.Nested
