import TightFreshFront

/-!
# A local lower wall suffices to keep record heights at least six

Reuse the checked triangle tables, not their global strip hypothesis.
A visit far enough west to lose the lower wall cannot read or write a
triangle cell. Its mask is retained as a legal exit, including when
the Boolean checker by itself would terminate on a negative height.
-/

namespace LangtonsAnt.WhiteBarrier.RecordCorner.LocalFront
open Nested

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


def far (n : Nat) (X B : Int) (u : State) : Prop :=
  u.pos.1 < X-n ∨ u.pos.1-X+n < weight u.pos-B

def floorAt (n : Nat) (X B : Int) (u : State) : Prop :=
  X-n-1 ≤ u.pos.1 → B ≤ weight u.pos

def blocks (n : Nat) (m : MaskTree) : Prop :=
  ∀ {s : State} {X B : Int} {b : Nat}, (B+1)%2 = axisParity s →
    s.pos.1 < X → far n X B s →
    agree n X B s.board b → m.has b = true →
    ∀ t, First s false X t → (∀ j, j ≤ t → floorAt n X B (run s j)) →
      6 ≤ weight (run s t).pos-B

private theorem outside_step {n f : Nat} {hs : List Int} {g : Nat → Bool}
    {s : State} {X B : Int} {b : Nat}
    (hn : 6 ≤ n) (hcover : covered n hs)
    (ha : (B+1)%2 = axisParity s)
    (hx : s.pos.1 < X) (hfar : far n X B s)
    (h0 : floorAt n X B s) (h1 : floorAt n X B (step s))
    (hag : agree n X B s.board b) (hg : g b = true)
    (hstart : ∀ h ∈ hs, Nested.check n g f b (h-n) h .south = true) :
    ∃ j, agree n X B (step s).board b ∧
      Nested.check n g j b ((step s).pos.1-X) (weight (step s).pos-B) (step s).dir = true := by
  unfold far at hfar
  unfold floorAt at h0 h1
  have hsame : agree n X B (step s).board b := by
    intro p hp
    have hne : p ≠ s.pos := by
      intro he
      rw [he] at hp
      obtain ⟨_,hl,hu⟩ := hp
      omega
    change flip s.board s.pos p = _
    rw [flip_other _ hne]
    exact hag _ hp
  by_cases hy : B ≤ weight (step s).pos
  · have hm : (step s).pos = move s.pos (step s).dir := rfl
    have hk : (step s).pos.1 = s.pos.1 + dx (step s).dir := by rw [hm,move_x]
    have hw : weight (step s).pos = weight s.pos + dy (step s).dir := by rw [hm,move_y]
    have hineq : -1 ≤ dy (step s).dir - dx (step s).dir := by cases (step s).dir <;> decide
    have hdx : dx (step s).dir ≤ 1 := by cases (step s).dir <;> decide
    by_cases hfar' : (step s).pos.1-X+n < weight (step s).pos-B
    · refine ⟨1,hsame,?_⟩
      rw [Nested.check,ite_eq_right (by omega)]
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
  · refine ⟨1,hsame,?_⟩
    rw [Nested.check,ite_eq_left (by omega)]

/-- Besides successful replay we carry acceptance of the current board
whenever the ant is below the floor, i.e. entirely west of the triangle. -/
theorem extend {n mask f : Nat} {hs : List Int} {small big : MaskTree}
    (hmin : 6 ≤ n+1) (hmax : n+1 ≤ 16)
    (hkeep : retains n mask)
    (hcover : covered (n+1) hs)
    (hprev : blocks n small)
    (hpass : big.all (Nested.passes (n+1) mask f hs small big) = true) :
    blocks (n+1) big := by
  intro s X B b ha hx hfar hag hb
  let g := Nested.accept mask small big
  have aux (t : Nat) (u : State) (b fuel : Nat) (ha : (B+1)%2 = axisParity u)
      (hag : agree (n+1) X B u.board b)
      (hcheck : Nested.check (n+1) g fuel b (u.pos.1-X) (weight u.pos-B) u.dir = true)
      (hneg : weight u.pos < B → g b = true)
      (ht : First u false X t) (hy : ∀ j, j ≤ t → floorAt (n+1) X B (run u j)) :
      6 ≤ weight (run u t).pos-B := by
    induction t generalizing u b fuel with
    | zero =>
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        have hline : u.pos.1 = X := ht.1
        have hbnd : B ≤ weight u.pos := hy 0 (by omega) (by rw [run_zero]; omega)
        rw [Nested.check, ite_eq_right (by omega), ite_eq_left (by omega)] at hcheck
        exact of_decide_eq_true hcheck
    | succ t ih =>
      have hx' : u.pos.1 < X := ht.2 0 (by omega)
      have h0 : floorAt (n+1) X B u := hy 0 (by omega)
      have h1 : floorAt (n+1) X B (step u) := hy 1 (by omega)
      have hrun (j : Nat) : run (step u) j = run u (j+1) := by
        rw [Nat.add_comm j 1,run_add]; rfl
      have htf : First (step u) false X t :=
        ⟨by rw [hrun]; exact ht.1, fun j hj => by rw [hrun]; exact ht.2 _ (by omega)⟩
      have hyf : ∀ j, j ≤ t → floorAt (n+1) X B (run (step u) j) :=
        fun j hj => by rw [hrun]; exact hy _ (by omega)
      cases fuel with
      | zero => contradiction
      | succ fuel =>
        by_cases hfar' : far (n+1) X B u
        · have hgo : g b = true := by
            by_cases hl : weight u.pos < B
            · exact hneg hl
            unfold far at hfar'
            rw [Nested.check,ite_eq_right (by omega),ite_eq_right (by omega),
              ite_eq_left (by omega)] at hcheck
            exact hcheck
          have his := Bool.or_eq_true_iff.mp (show big.has b || small.has (b &&& mask) from hgo)
          rcases his with hbig | hsmall
          · have hstart := MaskTree.of_all hpass hbig
            simp only [Nested.passes,List.all_eq_true] at hstart
            obtain ⟨k,hag',hk⟩ := outside_step hmin hcover ha hx' hfar' h0 h1 hag hgo hstart
            rw [← hrun]
            exact ih (step u) b k (ha.trans (axisParity_step u).symm)
              hag' hk (fun _ => hgo) htf hyf
          · refine hprev ha hx' ?_ (project hkeep hag) hsmall _ ht ?_
            · unfold far at *; omega
            · intro j hj hjx
              exact hy j hj (by omega)
        · unfold far at hfar'
          have hl : B ≤ weight u.pos := h0 (by omega)
          have hstep : u.pos.1-1 ≤ (step u).pos.1 := by
            change u.pos.1-1 ≤ (move u.pos (step u).dir).1
            rw [move_x]
            have : -1 ≤ dx (step u).dir := by cases (step u).dir <;> decide
            omega
          have hl' : B ≤ weight (step u).pos := h1 (by omega)
          rw [Nested.check,ite_eq_right (by omega),ite_eq_right (by omega),
            ite_eq_right (by omega)] at hcheck
          have hp : zone (n+1) X B u.pos := ⟨hx',hl,by omega⟩
          rw [← hrun]
          refine ih (step u) _ fuel (ha.trans (axisParity_step u).symm)
            (flip_agree hmax hag hp) ?_ (by intro h; omega) htf hyf
          simp only [step,move_x,move_y,hag _ hp,mark]
          rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros;omega]
          rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros;omega]
          exact hcheck
  intro t ht hy
  have hgo : g b = true := by simp [g,Nested.accept,hb]
  refine aux t s b 1 ha hag ?_ (fun _ => hgo) ht hy
  unfold far at hfar
  rw [Nested.check]
  split
  · rfl
  · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact hgo

private theorem blocks6 : blocks 6 tree6 := by
  intro s X B b _ _ _ _ hb
  contradiction

private theorem blocks7 : blocks 7 tree7 := by
  intro s X B b
  refine extend (n := 6) (mask := 0x100030007000f001f003f) (f := 20) (hs := [1, 3, 5])
    (by decide) (by decide) ?_ ?_ blocks6 ok_tree7
  · unfold retains; decide +kernel
  · intro h h0 hn he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem blocks8 : blocks 8 tree8 := by
  intro s X B b
  refine extend (n := 7) (mask := 0x100030007000f001f003f007f) (f := 58) (hs := [1, 3, 5, 7])
    (by decide) (by decide) ?_ ?_ blocks7 ok_tree8
  · unfold retains; decide +kernel
  · intro h h0 hn he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem blocks9 : blocks 9 tree9 := by
  intro s X B b
  refine extend (n := 8) (mask := 0x100030007000f001f003f007f00ff) (f := 76) (hs := [1, 3, 5, 7])
    (by decide) (by decide) ?_ ?_ blocks8 ok_tree9
  · unfold retains; decide +kernel
  · intro h h0 hn he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem blocks10 : blocks 10 tree10 := by
  intro s X B b
  refine extend (n := 9) (mask := 0x100030007000f001f003f007f00ff01ff) (f := 87) (hs := [1, 3, 5, 7, 9])
    (by decide) (by decide) ?_ ?_ blocks9 ok_tree10
  · unfold retains; decide +kernel
  · intro h h0 hn he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem first_east_six (s : State) (X B : Int) (ha : (B+1)%2 = axisParity s)
    (hx : s.pos.1 < X-10)
    (hw : ∀ p, zone 10 X B p → s.board p = false)
    (t : Nat) (ht : First s false X t)
    (hb : ∀ j, j ≤ t → X-11 ≤ (run s j).pos.1 → B ≤ weight (run s j).pos) :
    6 ≤ weight (run s t).pos-B := by
  refine blocks10 (b:=0) ha (by omega) (Or.inl (by omega)) ?_ (by decide +kernel) t ht ?_
  · intro p hp
    simp [hw p hp]
  · exact fun j hj hjx => hb _ hj (by omega)

#print axioms first_east_six

end LangtonsAnt.WhiteBarrier.RecordCorner.LocalFront
