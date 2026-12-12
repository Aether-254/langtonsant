import StripTile

/-!
# Exact shape of a returning side excursion

Enter row Y southwards at the right wall X of a three-column strip.
Suppose the path stays in that strip until it returns to row Y+1.
Even on an arbitrary board, the unused third column cannot be reached:
the path descends a two-column ladder and retraces it exactly, changing
just the two cells at the tip. The argument is local; there is no bound
on the height of the ladder or the amount of time to the return.
-/

namespace LangtonsAnt.StripTile

/-- Reject a tile state when it can only leave horizontally before
returning through the ceiling. Zero fuel never rejects. -/
private def blocked : Nat → Tile → Bool
  | 0, _ => false
  | f+1, t =>
    if 0 < t.y then false
    else if t.x < -2 ∨ 0 < t.x then true
    else if t.y < -1 then blocked f (lowIn t)
    else blocked f (play 0 t)

private theorem not_blocked {t z : Tile} {v : Bool} {a b : List Bool}
    (h : Trace 0 v t z a b) (hz : 0 < z.y) (ha : a = []) (f : Nat) :
    blocked f t = false := by
  induction h generalizing f with
  | done =>
    cases f with
    | zero => rfl
    | succ f => rw [blocked,ite_eq_left hz]
  | active hx hy _ ih =>
    cases f with
    | zero => rfl
    | succ f =>
      rw [blocked,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact ih hz ha f
  | under hx hy _ ih =>
    cases f with
    | zero => rfl
    | succ f =>
      rw [blocked,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hy]
      exact ih hz ha f
  | above => contradiction

private def startCheck (t : Tile) : Bool :=
  blocked 20 t || decide (color 0 t 0 0 = false ∧
    (color 0 t (-1) 0 = true → color 0 t (-1) (-1) = true))

private theorem starts : ∀ m : Fin 64, startCheck ⟨0,0,.south,m.val⟩ = true := by
  decide +kernel

/-- If the first pair of steps descends one more row, the middle
column must direct the following horizontal step back towards X. -/
theorem inward {s : State} {n : Nat} {X Y : Int}
    (hp : s.pos = (X,Y)) (hd : s.dir = .south)
    (hb : ∀ i, i < n →
      X-2 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X ∧ (run s i).pos.2 ≤ Y)
    (he : (run s n).pos.2 = Y+1) :
    s.board (X,Y) = false ∧ (s.board (X-1,Y) = true → s.board (X-1,Y-1) = true) := by
  have hr : Route 0 X Y s n :=
    ⟨Or.inl rfl,by simp [axisParity,weight,hp,hd,Direction.horizontal],
      fun i hi => ⟨(hb i hi).1,(hb i hi).2.1⟩,by omega,by intro h; contradiction⟩
  obtain ⟨m,hm⟩ := encode (s := s) (hi := 0) (X := X) (Y := Y) (x := 0) (y := 0)
    (Or.inl rfl) (by rw [hp]; simp) (by rw [hp]; simp) hd (by intro h; contradiction)
  obtain ⟨z,ht,hz⟩ := hr.project hm (v := false) (by intro h; contradiction)
  have hy := (hz.resolve_right (by intro h; have := h.1; contradiction)).2
  have ha : drops X (Y+0) s n = [] :=
    drops_empty (fun i hi => Or.inl (by have := hb i hi; omega))
  have hc := starts m
  rw [startCheck,not_blocked ht hy ha,Bool.false_or,decide_eq_true_eq] at hc
  have h₁ := hm.board 0 0 (by omega) (by omega) (by omega) (by omega)
  have h₂ := hm.board (-1) 0 (by omega) (by omega) (by omega) (by omega)
  have h₃ := hm.board (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  rw [Int.add_zero,Int.add_zero] at h₁
  rw [Int.add_zero] at h₂
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,h₁,h₂,h₃]
  exact hc

end LangtonsAnt.StripTile

namespace LangtonsAnt.StripLadder

/-- The two lanes of the ladder, indexed by the initial color that
turns southward traffic from that lane towards its partner. -/
def lane (X : Int) (r : Bool) : Int := if r then X-1 else X

def toggle (b : Board) (X Y : Int) : Board :=
  fun p => if (p.1 = X ∨ p.1 = X-1) ∧ p.2 = Y then !b p else b p

theorem toggle_off (b : Board) (X : Int) {Y : Int} {p : Point} (h : p.2 ≠ Y) :
    toggle b X Y p = b p := by
  simp [toggle,h]

theorem toggle_on (b : Board) (X Y : Int) (r : Bool) :
    toggle b X Y (lane X r,Y) = !b (lane X r,Y) := by
  cases r <;> simp [toggle,lane]

private theorem sandwich (b : Board) (X Y Z : Int) :
    toggle (toggle (toggle b X Y) X Z) X Y = toggle b X Z := by
  funext p
  unfold toggle
  split <;> split <;> simp

private theorem flips (b : Board) (X Y : Int) (r : Bool) :
    flip (flip b (lane X r,Y)) (lane X (!r),Y) = toggle b X Y := by
  funext p
  cases r <;> simp only [flip,lane,toggle,Prod.ext_iff,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;>
    repeat' first | split | omega | rfl

variable {s : State} {n : Nat} {X Y : Int} {r : Bool}

private theorem pair {down c : Bool} (hp : s.pos = (lane X r,Y))
    (hd : s.dir = if down then .south else .north)
    (hc : s.board (lane X r,Y) = if down then r else !r)
    (hc' : s.board (lane X (!r),Y) = c) :
    (run s 1).pos = (lane X (!r),Y) ∧
    (run s 2).pos = (lane X (!r),if c = r then Y+1 else Y-1) ∧
    (run s 2).dir = (if c = r then .north else .south) ∧
    (run s 2).board = toggle s.board X Y := by
  have h₁ : (run s 1).pos = (lane X (!r),Y) := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,hc]
    cases r <;> cases down <;> simp [turn,Direction.right,Direction.left,move,lane]
  have hn : (lane X (!r),Y) ≠ (lane X r,Y) := by cases r <;> simp [lane] <;> omega
  have h₂ : (run s 2).dir = (if c = r then .north else .south) := by
    change turn (flip s.board s.pos (run s 1).pos) (turn (s.board s.pos) s.dir) = _
    rw [h₁,hp,hd,hc,flip_other _ hn,hc']
    cases r <;> cases c <;> cases down <;> rfl
  refine ⟨h₁,?_,h₂,?_⟩
  · change move (run s 1).pos (run s 2).dir = _
    rw [h₁,h₂]
    split <;> rfl
  · change flip (flip s.board s.pos) (run s 1).pos = _
    rw [hp,h₁,flips]

def tipColor : Nat → Bool → Bool
  | 0, r => r
  | d+1, r => tipColor d (!r)

theorem tipColor_even (d : Nat) (r : Bool) : tipColor (2*d) r = r := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,tipColor,tipColor,Bool.not_not,ih]

def level (Y : Int) (d j : Nat) : Int :=
  if j ≤ d then Y-j else Y-d+(j-d:Nat)

/-- A descending leg. The middle-lane case is used internally to peel
one row at a time. Its inward color is forced by the preceding row. -/
structure Leg (s : State) (n : Nat) (X Y : Int) (r : Bool) : Prop where
  start : s.pos = (lane X r,Y)
  dir : s.dir = .south
  ready : r = true → s.board (X-1,Y) = true
  pre : ∀ i, i < n →
    X-2 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X ∧ (run s i).pos.2 ≤ Y
  endY : (run s n).pos.2 = Y+1

/-- In the initial board, all rows above the tip are white on the
right and black in the middle. At the tip the two colors agree. -/
structure Ladder (s : State) (n : Nat) (X Y : Int) (r : Bool) (d : Nat) : Prop where
  time : n = 4*d+2
  finish : (run s n).pos = (lane X (!r),Y+1)
  dir : (run s n).dir = .north
  board : (run s n).board = toggle s.board X (Y-d)
  within : ∀ i, i < n → X-1 ≤ (run s i).pos.1 ∧ Y-d ≤ (run s i).pos.2
  reach : ∃ i, i < n ∧ (run s i).pos.2 = Y-d
  body : ∀ u, Y-d < u → u ≤ Y → s.board (X,u) = false ∧ s.board (X-1,u) = true
  tip : ∀ a, s.board (lane X a,Y-d) = tipColor d r
  path : ∀ j, j ≤ 2*d →
    (run s (2*j)).pos = (lane X (tipColor j r),level Y d j) ∧
    (run s (2*j+1)).pos = (lane X (!(tipColor j r)),level Y d j)

private theorem Leg.colors (h : Leg s n X Y r) :
    s.board (lane X r,Y) = r ∧
      (s.board (lane X (!r),Y) = (!r) → (!r) = true → s.board (X-1,Y-1) = true) := by
  cases r with
  | false =>
    have hi := StripTile.inward (X := X) h.start h.dir h.pre h.endY
    exact ⟨hi.1,fun he _ => hi.2 he⟩
  | true =>
    exact ⟨h.ready rfl,by intro _ he; contradiction⟩

private theorem Leg.last_pair (h : Leg s n X Y r) {m : Nat} (hm : m ≤ n)
    (h₀ : (run s m).pos.2 = Y) (h₁ : (run (run s m) 1).pos.2 = Y)
    (h₂ : (run (run s m) 2).pos.2 = Y+1) : n = m+2 := by
  rw [← run_add] at h₁ h₂
  have ha := h.endY
  by_cases he : m+2 < n
  · have := h.pre _ he
    omega
  by_cases h' : n = m
  · rw [h'] at ha
    omega
  by_cases h'' : n = m+1
  · rw [h''] at ha
    omega
  omega

private theorem bounds_two {i : Nat} (h₀ : s.pos = (lane X r,Y))
    (h₁ : (run s 1).pos = (lane X (!r),Y)) (hi : i < 2) :
    X-1 ≤ (run s i).pos.1 ∧ (run s i).pos.2 = Y := by
  have hl (a : Bool) : X-1 ≤ lane X a := by cases a <;> simp [lane] <;> omega
  have : i = 0 ∨ i = 1 := by omega
  rcases this with hi|hi
  · rw [hi,run_zero,h₀]
    exact ⟨hl _,rfl⟩
  · rw [hi,h₁]
    exact ⟨hl _,rfl⟩

private theorem Leg.immediate (h : Leg s n X Y r)
    (hc : s.board (lane X r,Y) = r) (ha : s.board (lane X (!r),Y) = r) :
    Ladder s n X Y r 0 := by
  obtain ⟨p₁,p₂,d₂,b₂⟩ := pair (down := true) h.start h.dir hc ha
  rw [ite_eq_left rfl] at p₂ d₂
  have hn : n = 2 := h.last_pair (m := 0) (by omega) (congrArg Prod.snd h.start)
    (congrArg Prod.snd p₁) (congrArg Prod.snd p₂)
  subst n
  refine ⟨rfl,p₂,d₂,by simpa using b₂,?_,?_,?_,?_,?_⟩
  · intro i hi
    have := bounds_two h.start p₁ hi
    omega
  · exact ⟨0,by omega,by rw [run_zero,h.start]; simp⟩
  · intro u hl hu
    omega
  · intro a
    simp [tipColor]
    cases r <;> cases a <;> first | exact hc | exact ha
  · intro j hj
    have : j = 0 := by omega
    subst j
    simpa [level,tipColor] using And.intro h.start p₁

private theorem Leg.tail (h : Leg s n X Y r)
    (hc : s.board (lane X r,Y) = r) (ha : s.board (lane X (!r),Y) = (!r)) :
    ∃ k, 2+k ≤ n ∧ Leg (run s 2) k X (Y-1) (!r) ∧
      (run s 1).pos = (lane X (!r),Y) ∧ (run s 2).board = toggle s.board X Y := by
  obtain ⟨p₁,p₂,d₂,b₂⟩ := pair (down := true) h.start h.dir hc ha
  have hne : (!r) ≠ r := by cases r <;> decide
  rw [ite_eq_right hne] at p₂ d₂
  have hn : 2 ≤ n := by
    by_cases he : n < 2
    · have := bounds_two h.start p₁ he
      have := h.endY
      omega
    omega
  have hend : Y ≤ (run (run s 2) (n-2)).pos.2 := by
    rw [← run_add,show 2+(n-2)=n by omega,h.endY]
    omega
  obtain ⟨k,_,hkn,hp,_,hpre⟩ := StripTile.first_up (by rw [p₂]; omega) hend
  refine ⟨k,by omega,⟨p₂,d₂,?_,?_,by omega⟩,p₁,b₂⟩
  · intro hr
    rw [b₂,toggle_off _ _ (by omega)]
    exact h.colors.2 ha hr
  · intro i hi
    have hb := h.pre (2+i) (by omega)
    have hh := hpre i hi
    rw [run_add] at hb
    omega

private theorem backtrack {t : State} {Z : Int}
    (hp : t.pos = (lane X r,Y)) (hd : t.dir = .north)
    (hb : t.board = toggle (toggle s.board X Y) X Z) (hz : Z < Y)
    (hc : s.board (lane X r,Y) = r) (ha : s.board (lane X (!r),Y) = (!r)) :
    (run t 1).pos = (lane X (!r),Y) ∧
    (run t 2).pos = (lane X (!r),Y+1) ∧
    (run t 2).dir = .north ∧ (run t 2).board = toggle s.board X Z := by
  have hc' : t.board (lane X r,Y) = (!r) := by
    rw [hb,toggle_off _ _ (by omega),toggle_on,hc]
  have ha' : t.board (lane X (!r),Y) = r := by
    rw [hb,toggle_off _ _ (by omega),toggle_on,ha,Bool.not_not]
  obtain ⟨p₁,p₂,d₂,b₂⟩ := pair (down := false) hp hd hc' ha'
  rw [ite_eq_left rfl] at p₂ d₂
  rw [hb,sandwich] at b₂
  exact ⟨p₁,p₂,d₂,b₂⟩

theorem Leg.ladder (h : Leg s n X Y r) : ∃ d, Ladder s n X Y r d := by
  induction n using Nat.strongRecOn generalizing s Y r with
  | ind n ih =>
    have hc := h.colors.1
    by_cases he : s.board (lane X (!r),Y) = r
    · exact ⟨0,h.immediate hc he⟩
    have ha : s.board (lane X (!r),Y) = (!r) := by
      cases r <;> simp_all
    obtain ⟨k,hk,ht,p₁,b₂⟩ := h.tail hc ha
    obtain ⟨d,hl⟩ := ih k (by omega) ht
    have hp : (run s (2+k)).pos = (lane X r,Y) := by
      rw [run_add,hl.finish,Bool.not_not,show Y-1+1=Y by omega]
    have hd : (run s (2+k)).dir = .north := by rw [run_add,hl.dir]
    have hy : Y-1-d = Y-((d+1:Nat):Int) := by omega
    have hb : (run s (2+k)).board = toggle (toggle s.board X Y) X (Y-1-d) := by
      rw [run_add,hl.board,b₂]
    obtain ⟨q₁,q₂,e₂,c₂⟩ := backtrack (s := s) hp hd hb (by omega) hc ha
    have hn := h.last_pair hk (congrArg Prod.snd hp) (congrArg Prod.snd q₁)
      (congrArg Prod.snd q₂)
    rw [← run_add,← hn] at q₂ e₂ c₂
    refine ⟨d+1,by have := hl.time; omega,q₂,e₂,by rw [c₂,hy],?_,?_,?_,?_,?_⟩
    · intro i hi
      by_cases hi₁ : i < 2
      · have := bounds_two h.start p₁ hi₁
        omega
      by_cases hi₂ : i < 2+k
      · have := hl.within (i-2) (by omega)
        rw [← run_add,show 2+(i-2)=i by omega] at this
        omega
      have := bounds_two hp q₁ (i := i-(2+k)) (by omega)
      rw [← run_add,show 2+k+(i-(2+k))=i by omega] at this
      omega
    · obtain ⟨i,hi,hi'⟩ := hl.reach
      exact ⟨2+i,by omega,by rw [run_add,hi',hy]⟩
    · intro u hu hu'
      by_cases hu₀ : u = Y
      · subst u
        cases r
        · exact ⟨hc,ha⟩
        · exact ⟨ha,hc⟩
      have hh := hl.body u (by omega) (by omega)
      rw [b₂,toggle_off _ _ (by omega),toggle_off _ _ (by omega)] at hh
      exact hh
    · intro a
      have hh := hl.tip a
      rw [b₂,toggle_off _ _ (by omega),hy] at hh
      exact hh

    · intro j hj
      by_cases hj' : j = 2*(d+1)
      · have hlev : level Y (d+1) (2*(d+1)) = Y := by unfold level; split <;> omega
        have htime : 2*(2*(d+1)) = 2+k := by have := hl.time; omega
        rw [hj',hlev,htime,tipColor_even]
        rw [← run_add] at q₁
        exact ⟨hp,q₁⟩
      cases j with
      | zero =>
        have hlev : level Y (d+1) 0 = Y := by simp [level]
        rw [hlev]
        exact ⟨h.start,p₁⟩
      | succ j =>
        have hlev : level Y (d+1) (j+1) = level (Y-1) d j := by
          unfold level
          split <;> split <;> omega
        obtain ⟨he,ho⟩ := hl.path j (by omega)
        rw [← run_add,show 2+2*j=2*(j+1) by omega] at he
        rw [← run_add,show 2+(2*j+1)=2*(j+1)+1 by omega] at ho
        rw [hlev,tipColor]
        exact ⟨he,ho⟩

/-- Main form, with no assumptions at all on the initial board. -/
theorem side_return (hp : s.pos = (X,Y)) (hd : s.dir = .south)
    (hb : ∀ i, i < n →
      X-2 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X ∧ (run s i).pos.2 ≤ Y)
    (he : (run s n).pos.2 = Y+1) :
    ∃ d, Ladder s n X Y false d :=
  Leg.ladder ⟨hp,hd,by intro h; contradiction,hb,he⟩

theorem Ladder.retrace {d : Nat} (h : Ladder s n X Y r d) (j : Nat) (hj : j ≤ d) :
    (run s (4*d-2*j)).pos = (run s (2*j)).pos ∧
    (run s (4*d-2*j+1)).pos = (run s (2*j+1)).pos := by
  have he : tipColor (2*d-j) r = tipColor j r := by
    by_cases hm : j%2 = 0
    · rw [show 2*d-j=2*(d-j/2) by omega,tipColor_even,
        show j=2*(j/2) by omega,tipColor_even]
    · rw [show 2*d-j=2*(d-j/2-1)+1 by omega,tipColor,tipColor_even,
        show j=2*(j/2)+1 by omega,tipColor,tipColor_even]
  have hl : level Y d (2*d-j) = level Y d j := by
    unfold level
    split <;> omega
  obtain ⟨ha,hb⟩ := h.path (2*d-j) (by omega)
  obtain ⟨hc,hd⟩ := h.path j (by omega)
  rw [he,hl,show 2*(2*d-j)=4*d-2*j by omega] at ha hb
  exact ⟨ha.trans hc.symm,hb.trans hd.symm⟩

/-- On an initially white rightmost column the tip must be at even
depth. The paired tip cells both turn black and no other bit changes. -/
theorem Ladder.white_tip {d : Nat} (h : Ladder s n X Y false d)
    (hw : ∀ z, s.board (X,z) = false) :
    d % 2 = 0 ∧ (run s n).board (X,Y-d) = true ∧
    (run s n).board (X-1,Y-d) = true := by
  have he : tipColor d false = false := (h.tip false).symm.trans (hw _)
  have both (a : Bool) : (run s n).board (lane X a,Y-d) = true := by
    rw [h.board,toggle_on,h.tip a,he]
    rfl
  refine ⟨?_,both false,both true⟩
  by_cases hm : d%2 = 0
  · exact hm
  rw [show d=2*(d/2)+1 by omega,tipColor,tipColor_even] at he
  contradiction

/-- The middle cell on the entry row is black after the return,
irrespective of the length of the excursion. -/
theorem Ladder.middle {d : Nat} (h : Ladder s n X Y false d) :
    (run s n).board (X-1,Y) = true := by
  rw [h.board]
  cases d with
  | zero =>
    have ht := h.tip true
    simp [lane,tipColor] at ht
    simp [toggle,ht]
  | succ d =>
    rw [toggle_off _ _ (by omega)]
    exact (h.body Y (by omega) (by omega)).2

private theorem Ladder.solid {d : Nat} (h : Ladder s n X Y r d) :
    s.board (X,Y-d) = s.board (X-1,Y-d) :=
  (h.tip false).trans (h.tip true).symm

/-- The two flipped cells block a second return down the same side,
unless at least one of the ladder cells has been changed in between. -/
theorem Ladder.no_repeat {d e m : Nat} {t : State} (h : Ladder s n X Y r d)
    (h' : Ladder t m X Y r e)
    (same : ∀ a u, u ≤ Y → t.board (lane X a,u) = (run s n).board (lane X a,u)) :
    False := by
  have hs (a u) (hu : u ≤ Y) :
      t.board (lane X a,u) = toggle s.board X (Y-d) (lane X a,u) := by
    rw [same a u hu,h.board]
  by_cases he : d < e
  · have ht (a) := hs a (Y-d) (by omega)
    have h1 : t.board (X,Y-d) = !s.board (X,Y-d) :=
      (ht false).trans (toggle_on s.board X (Y-d) false)
    have h2 : t.board (X-1,Y-d) = !s.board (X-1,Y-d) :=
      (ht true).trans (toggle_on s.board X (Y-d) true)
    obtain ⟨hf,hg⟩ := h'.body (Y-d) (by omega) (by omega)
    rw [h1,h.solid,← h2] at hf
    rw [hg] at hf
    contradiction
  by_cases he' : e < d
  · have ht (a) : t.board (lane X a,Y-e) = s.board (lane X a,Y-e) := by
      rw [hs a _ (by omega),toggle_off _ _ (by omega)]
    have heq := (ht false).symm.trans (h'.solid.trans (ht true))
    obtain ⟨hf,hg⟩ := h.body (Y-e) (by omega) (by omega)
    change s.board (X,Y-e) = s.board (X-1,Y-e) at heq
    rw [hf,hg] at heq
    contradiction
  have : d = e := by omega
  subst e
  have heq := hs false (Y-d) (by omega)
  rw [toggle_on,h.tip,h'.tip] at heq
  cases hc : tipColor d r <;> rw [hc] at heq <;> contradiction

end LangtonsAnt.StripLadder
