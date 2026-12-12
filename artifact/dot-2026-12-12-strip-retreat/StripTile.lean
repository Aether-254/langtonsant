import LangtonsAnt

/-!
# Three-column return maps

The head can only enter an odd-offset row vertically at the middle
column of a three-column strip (for the alignment fixed below).
Record what happens inside a short tile, compressing each outside
excursion to its forced re-entry. There is no bound on its duration.

The tile consists of columns X-2 .. X and rows Y-1 .. Y+hi.
Use hi = 0 for the two-row return map, hi = 1 at a record exit.
-/

namespace LangtonsAnt.StripTile

structure Tile where
  x : Int
  y : Int
  dir : Direction
  bits : Nat
  deriving DecidableEq, Repr

def key (hi x y : Int) : Nat :=
  (if hi = 1 then (x+2)*3 + y+1 else (x+2)*2 + y+1).toNat

def color (hi : Int) (t : Tile) (x y : Int) : Bool :=
  t.bits.testBit (key hi x y)

def play (hi : Int) (t : Tile) : Tile :=
  let d := turn (color hi t t.x t.y) t.dir
  let p := move (t.x,t.y) d
  ⟨p.1,p.2,d,t.bits ^^^ 2 ^ key hi t.x t.y⟩

structure Matches (hi X Y : Int) (s : State) (t : Tile) : Prop where
  x : s.pos.1 = X+t.x
  y : s.pos.2 = Y+t.y
  dir : s.dir = t.dir
  board : ∀ i j, -2 ≤ i → i ≤ 0 → -1 ≤ j → j ≤ hi →
    s.board (X+i,Y+j) = color hi t i j

private def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => 2 * pack n (fun k => f (k+1)) + if f 0 then 1 else 0

private theorem pack_lt (n : Nat) (f : Nat → Bool) : pack n f < 2^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.pow_succ]
    have := ih (fun k => f (k+1))
    split <;> omega

private theorem pack_bit (n : Nat) (f : Nat → Bool) (k : Nat) :
    (pack n f).testBit k = if k < n then f k else false := by
  induction n generalizing f k with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      cases h : f 0 <;> simp <;> omega
    | succ k =>
      rw [Nat.testBit_succ]
      have he : (2 * pack n (fun k => f (k+1)) + if f 0 then 1 else 0) / 2 =
          pack n (fun k => f (k+1)) := by split <;> omega
      simp only [he,ih,Nat.succ_lt_succ_iff]

theorem encode {hi X Y x y : Int} {s : State} {d : Direction}
    (hh : hi = 0 ∨ hi = 1)
    (hx : s.pos.1 = X+x) (hy : s.pos.2 = Y+y) (hd : s.dir = d)
    (hw : hi = 1 → ∀ j, s.board (X,j) = false) :
    ∃ m : Fin 64, Matches hi X Y s ⟨x,y,d,m.val⟩ := by
  let f (k : Nat) := if hi = 1 then
      s.board (X+(k/3:Int)-2,Y+(k%3:Int)-1)
    else s.board (X+(k/2:Int)-2,Y+(k%2:Int)-1)
  refine ⟨⟨pack 6 f,pack_lt 6 f⟩,hx,hy,hd,?_⟩
  intro i j hi₁ hi₂ hj₁ hj₂
  change _ = (pack 6 f).testBit (key hi i j)
  rw [pack_bit]
  unfold f key
  rcases hh with h|h <;> subst hi <;> simp only [show ¬ (0 : Int) = 1 by decide,↓reduceIte]
  · rw [ite_eq_left (by omega)]
    congr 2 <;> omega
  · split
    · congr 2 <;> omega
    · have : i = 0 := by omega
      rw [this,Int.add_zero,hw rfl]

theorem Matches.play {hi X Y : Int} {s : State} {t : Tile}
    (h : Matches hi X Y s t) (hh : hi = 0 ∨ hi = 1)
    (hx : -2 ≤ t.x ∧ t.x ≤ 0) (hy : -1 ≤ t.y ∧ t.y ≤ hi) :
    Matches hi X Y (step s) (StripTile.play hi t) := by
  have hp : s.pos = (X+t.x,Y+t.y) := Prod.ext h.x h.y
  have hc := h.board _ _ hx.1 hx.2 hy.1 hy.2
  constructor
  · simp only [step,StripTile.play,hp,hc,h.dir]
    cases turn (color hi t t.x t.y) t.dir <;> simp [move] <;> omega
  · simp only [step,StripTile.play,hp,hc,h.dir]
    cases turn (color hi t t.x t.y) t.dir <;> simp [move] <;> omega
  · simp only [step,StripTile.play,hp,hc,h.dir]
  · intro i j i₁ i₂ j₁ j₂
    simp only [step,StripTile.play,hp,color,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases he : i = t.x ∧ j = t.y
    · obtain ⟨rfl,rfl⟩ := he
      simp only [flip_same,hc,color,decide_true,Bool.xor_true]
    · have hn : (X+i,Y+j) ≠ (X+t.x,Y+t.y) := by
        simp only [ne_eq,Prod.mk.injEq]
        omega
      have hk : key hi t.x t.y ≠ key hi i j := by
        unfold key
        split <;> omega
      rw [flip_other _ hn,h.board i j i₁ i₂ j₁ j₂,decide_eq_false hk,Bool.xor_false]
      rfl

/-- List each downward crossing into row z; true denotes column X. -/
def dropAt (X z : Int) (s : State) : List Bool :=
  if s.pos.2 = z+1 ∧ (step s).pos.2 = z then [decide (s.pos.1 = X)] else []

def drops (X z : Int) (s : State) : Nat → List Bool
  | 0 => []
  | n+1 => drops X z s n ++ dropAt X z (run s n)

theorem drops_add (X z : Int) (s : State) (n k : Nat) :
    drops X z s (n+k) = drops X z s n ++ drops X z (run s n) k := by
  induction k with
  | zero => simp [drops]
  | succ k ih =>
    rw [Nat.add_succ,drops,ih,drops,run_add,List.append_assoc]

theorem drops_empty {X z : Int} {s : State} {n : Nat}
    (h : ∀ j, j < n → (run s j).pos.2 ≠ z+1 ∨ (run s (j+1)).pos.2 ≠ z) :
    drops X z s n = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : dropAt X z (run s n) = [] := by
      have hh := h n (by omega)
      rw [run_succ] at hh
      unfold dropAt
      split <;> first | omega | rfl
    rw [drops,ht,ih (fun j hj => h j (by omega))]
    rfl

private theorem first {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ k, k ≤ n ∧ P k ∧ ∀ i, i < k → ¬ P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ i, i < n ∧ P i
    · obtain ⟨i,hi,hp⟩ := he
      obtain ⟨k,hk,hj,ht⟩ := ih i hi hp
      exact ⟨k,by omega,hj,ht⟩
    exact ⟨n,by omega,h,fun i hi hp => he ⟨i,hi,hp⟩⟩

private theorem unvisited {s : State} {n : Nat} {p : Point}
    (h : ∀ j, j < n → p.2 ≠ (run s j).pos.2) :
    (run s n).board p = s.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : p ≠ (run s n).pos := fun he => h n (by omega) (congrArg Prod.snd he)
    exact (flip_other _ he).trans (ih (fun j hj => h j (by omega)))

theorem first_up {s : State} {n : Nat} {z : Int}
    (ha : s.pos.2 < z) (hb : z ≤ (run s n).pos.2) :
    ∃ k, 0 < k ∧ k ≤ n ∧ (run s k).pos.2 = z ∧ (run s k).dir = .north ∧
      ∀ i, i < k → (run s i).pos.2 < z := by
  obtain ⟨k,hk,hj,ht⟩ := first (P := fun i => z ≤ (run s i).pos.2) hb
  cases k with
  | zero => rw [run_zero] at hj; omega
  | succ k =>
    refine ⟨k+1,by omega,hk,?_,?_,fun i hi => Int.lt_of_not_ge (ht i hi)⟩
    all_goals
      have hi := ht k (by omega)
      have hp : (run s (k+1)).pos = move (run s k).pos (run s (k+1)).dir := rfl
      rw [hp] at hj
      cases hd : (run s (k+1)).dir <;> rw [hd] at hj <;>
        simp [move] at hj <;> first | omega | rfl | rw [hp,hd]; simp [move]; omega

theorem first_down {s : State} {n : Nat} {z : Int}
    (ha : z < s.pos.2) (hb : (run s n).pos.2 ≤ z) :
    ∃ k, 0 < k ∧ k ≤ n ∧ (run s k).pos.2 = z ∧ (run s k).dir = .south ∧
      ∀ i, i < k → z < (run s i).pos.2 := by
  obtain ⟨k,hk,hj,ht⟩ := first (P := fun i => (run s i).pos.2 ≤ z) hb
  cases k with
  | zero => rw [run_zero] at hj; omega
  | succ k =>
    refine ⟨k+1,by omega,hk,?_,?_,fun i hi => Int.lt_of_not_ge (ht i hi)⟩
    all_goals
      have hi := ht k (by omega)
      have hp : (run s (k+1)).pos = move (run s k).pos (run s (k+1)).dir := rfl
      rw [hp] at hj
      cases hd : (run s (k+1)).dir <;> rw [hd] at hj <;>
        simp [move] at hj <;> first | omega | rfl | rw [hp,hd]; simp [move]; omega

theorem drops_first {s : State} {k : Nat} {z X : Int}
    (hk : 0 < k) (hy : (run s k).pos.2 = z) (hd : (run s k).dir = .south)
    (ht : ∀ i, i < k → z < (run s i).pos.2) :
    drops X z s k = [decide ((run s k).pos.1 = X)] := by
  cases k with
  | zero => omega
  | succ k =>
    have h0 : drops X z s k = [] :=
      drops_empty (fun j hj => Or.inr (by have := ht (j+1) (by omega); omega))
    have hp : (run s (k+1)).pos = move (run s k).pos (run s (k+1)).dir := rfl
    rw [hd] at hp
    change (run s (k+1)).pos = ((run s k).pos.1,(run s k).pos.2-1) at hp
    have hi := hy
    rw [hp] at hi
    rw [drops,h0,List.nil_append,dropAt,← run_succ,ite_eq_left (by omega),hp]

def lowIn (t : Tile) : Tile := ⟨-1,-1,.north,t.bits⟩
def highIn (hi x : Int) (t : Tile) : Tile := ⟨x,hi,.south,t.bits⟩

def tickDrop (hi : Int) (t : Tile) : List Bool :=
  if t.y = -1 ∧ (play hi t).y = -2 then [decide (t.x = 0)] else []

/-- The two logs are the downward crossings of the top and bottom cuts.
The flag v certifies an untouched white square just beyond the upper right.
After the first excursion through the ceiling that information is discarded. -/
inductive Trace (hi : Int) : Bool → Tile → Tile → List Bool → List Bool → Prop
  | done {v t} : Trace hi v t t [] []
  | active {v t z a b} (hx : -2 ≤ t.x ∧ t.x ≤ 0) (hy : -1 ≤ t.y ∧ t.y ≤ hi)
      (h : Trace hi v (play hi t) z a b) :
      Trace hi v t z a (tickDrop hi t ++ b)
  | under {v t z a b} (hx : -2 ≤ t.x ∧ t.x ≤ 0) (hy : t.y < -1)
      (h : Trace hi v (lowIn t) z a b) :
      Trace hi v t z a b
  | above {v t z a b x} (hx : -2 ≤ t.x ∧ t.x ≤ 0) (hy : hi < t.y)
      (hv : v = true → t.x ≠ 0) (hc : hi = 1 → x = -1)
      (h : Trace hi false (highIn hi x t) z a b) :
      Trace hi v t z (decide (x = 0)::a) b

structure Route (hi X Y : Int) (s : State) (n : Nat) : Prop where
  height : hi = 0 ∨ hi = 1
  aligned : axisParity s = (X+Y)%2
  band : ∀ k, k < n → X-2 ≤ (run s k).pos.1 ∧ (run s k).pos.1 ≤ X
  out : hi = 0 → Y < (run s n).pos.2
  exit : hi = 1 → (run s n).pos = (X+1,Y)

def Virgin (hi X Y : Int) (s : State) (v : Bool) : Prop :=
  v = true → hi = 1 ∧ s.board (X,Y+2) = false ∧
    (s.pos.2 ≤ Y+1 ∨ (s.pos.2 = Y+2 ∧ s.dir = .north))

def AtEnd (hi X Y : Int) (s : State) (t : Tile) : Prop :=
  (hi = 0 ∧ 0 < t.y) ∨ (hi = 1 ∧ Matches hi X Y s t)

variable {hi X Y : Int} {s : State} {n : Nat} {v : Bool} {t : Tile}

theorem Route.skip (h : Route hi X Y s n) {k : Nat} (hk : k ≤ n) :
    Route hi X Y (run s k) (n-k) := by
  refine ⟨h.height,(axisParity_run s k).trans h.aligned,?_,?_,?_⟩
  · intro i hi'
    rw [← run_add]
    exact h.band _ (by omega)
  · rw [← run_add,show k+(n-k)=n by omega]
    exact h.out
  · rw [← run_add,show k+(n-k)=n by omega]
    exact h.exit

theorem Route.center (h : Route hi X Y s n) {k : Nat} (hk : k ≤ n)
    (hy : (run s k).pos.2 = Y-1 ∨ (run s k).pos.2 = Y+1 ∧ hi = 1)
    (hd : (run s k).dir = .north ∨ (run s k).dir = .south) :
    (run s k).pos.1 = X-1 := by
  have hn : k < n := by
    by_cases he : k = n
    · subst k
      rcases h.height with hh|hh
      · have := h.out hh; omega
      · have := congrArg Prod.snd (h.exit hh); omega
    omega
  have hb := h.band k hn
  have ha := (axisParity_run s k).trans h.aligned
  rcases hd with hd|hd <;> simp [axisParity,weight,hd,Direction.horizontal] at ha <;> omega

theorem Virgin.step (hv : Virgin hi X Y s v) (hy : s.pos.2 ≤ Y+hi) :
    Virgin hi X Y (LangtonsAnt.step s) v := by
  intro h
  obtain ⟨hh,hb,_⟩ := hv h
  refine ⟨hh,?_,?_⟩
  · exact (flip_other _ (show (X,Y+2) ≠ s.pos by
      intro he; have := congrArg Prod.snd he; omega)).trans hb
  · have hp : (LangtonsAnt.step s).pos = move s.pos (LangtonsAnt.step s).dir := rfl
    rw [hp]
    cases (LangtonsAnt.step s).dir <;> simp [move] <;> omega

theorem Route.first_upper (h : Route hi X Y s n) (hn : 0 < n)
    (hv : Virgin hi X Y s v) (hy : Y+hi < s.pos.2) (hs : v = true) :
    s.pos.1 ≠ X := by
  intro hx
  obtain ⟨hh,hb,hp⟩ := hv hs
  obtain ⟨he,hd⟩ := hp.resolve_left (by omega)
  have hs' : s.pos = (X,Y+2) := Prod.ext hx he
  have ht : (run s 1).pos = (X+1,Y+2) := by
    simp [step,hs',hb,hd,turn,Direction.right,move]
  by_cases hn' : n = 1
  · subst n
    rw [h.exit hh] at ht
    have := congrArg Prod.snd ht
    omega
  have := h.band 1 (by omega)
  rw [ht] at this
  omega

theorem Matches.drop (h : Matches hi X Y s t) (h' : Matches hi X Y (step s) (StripTile.play hi t)) :
    dropAt X (Y-2) s = tickDrop hi t := by
  unfold dropAt tickDrop
  rw [h.y,h'.y,h.x]
  simp only [show X+t.x = X ↔ t.x = 0 by omega]
  split <;> split <;> first | rfl | omega

theorem drops_split (X z : Int) (s : State) {n k : Nat} (h : k ≤ n) :
    drops X z s n = drops X z s k ++ drops X z (run s k) (n-k) :=
  (congrArg (drops X z s) (show n = k+(n-k) by omega)).trans (drops_add _ _ _ _ _)

/-- Soundness of tile compression. All skips are genuine first returns.
Only the label on a downwards re-entry through the ceiling is retained. -/
theorem Route.project (h : Route hi X Y s n) (hm : Matches hi X Y s t)
    (hv : Virgin hi X Y s v) :
    ∃ z, Trace hi v t z (drops X (Y+hi) s n) (drops X (Y-2) s n) ∧
      AtEnd hi X Y (run s n) z := by
  induction n using Nat.strongRecOn generalizing s t v with
  | ind n ih =>
    have hx := hm.x
    have hy := hm.y
    have hh := h.height
    by_cases hn : n = 0
    · subst n
      refine ⟨t,.done,?_⟩
      rcases hh with he|he
      · have := h.out he
        rw [run_zero] at this
        exact Or.inl ⟨he,by omega⟩
      exact Or.inr ⟨he,hm⟩
    have hb : -2 ≤ t.x ∧ t.x ≤ 0 := by
      have := h.band 0 (by omega)
      rw [run_zero] at this
      omega
    by_cases hlo : t.y < -1
    · have hend : Y-1 ≤ (run s n).pos.2 := by
        rcases hh with he|he
        · have := h.out he; omega
        · rw [h.exit he]; omega
      obtain ⟨k,hk,hkn,hpos,hdir,hpre⟩ := first_up (by omega) hend
      have hmid := h.center hkn (Or.inl hpos) (Or.inl hdir)
      have hm' : Matches hi X Y (run s k) (lowIn t) := by
        refine ⟨by simp [lowIn]; omega,by simp [lowIn]; omega,hdir,?_⟩
        intro i j i₁ i₂ j₁ j₂
        rw [unvisited (p := (X+i,Y+j)) (fun a ha => by have := hpre a ha; omega)]
        exact hm.board i j i₁ i₂ j₁ j₂
      have hv' : Virgin hi X Y (run s k) v := by
        intro hp
        obtain ⟨he,hb',_⟩ := hv hp
        refine ⟨he,?_,Or.inl (by omega)⟩
        rw [unvisited (p := (X,Y+2)) (fun a ha => by have := hpre a ha; omega),hb']
      obtain ⟨z,ht,hz⟩ := ih (n-k) (by omega) (h.skip hkn) hm' hv'
      rw [← run_add, show k+(n-k)=n by omega] at hz
      refine ⟨z,?_,hz⟩
      have hz₁ : drops X (Y+hi) s k = [] :=
        drops_empty (fun i hi' => Or.inl (by have := hpre i hi'; omega))
      have hz₂ : drops X (Y-2) s k = [] :=
        drops_empty (fun i hi' => Or.inl (by have := hpre i hi'; omega))
      rw [drops_split X (Y+hi) s hkn,drops_split X (Y-2) s hkn,hz₁,hz₂]
      exact .under hb hlo ht
    by_cases hhi : hi < t.y
    · by_cases he : ∃ i, i ≤ n ∧ (run s i).pos.2 ≤ Y+hi
      · obtain ⟨i,hin,hit⟩ := he
        obtain ⟨k,hk,hki,hpos,hdir,hpre⟩ := first_down (by omega) hit
        have hkn : k ≤ n := by omega
        let x := (run s k).pos.1-X
        have hm' : Matches hi X Y (run s k) (highIn hi x t) := by
          refine ⟨by simp [highIn,x]; omega,hpos,hdir,?_⟩
          intro i j i₁ i₂ j₁ j₂
          rw [unvisited (p := (X+i,Y+j)) (fun a ha => by have := hpre a ha; omega)]
          exact hm.board i j i₁ i₂ j₁ j₂
        obtain ⟨z,ht,hz⟩ := ih (n-k) (by omega) (h.skip hkn) hm' (v := false)
          (fun h => by contradiction)
        rw [← run_add, show k+(n-k)=n by omega] at hz
        refine ⟨z,?_,hz⟩
        have hz₁ : drops X (Y+hi) s k = [decide (x = 0)] := by
          rw [drops_first hk hpos hdir hpre]
          simp only [show (run s k).pos.1 = X ↔ x = 0 by unfold x; omega]
        have hz₂ : drops X (Y-2) s k = [] :=
          drops_empty (fun j hj => Or.inl (by have := hpre j hj; omega))
        rw [drops_split X (Y+hi) s hkn,drops_split X (Y-2) s hkn,hz₁,hz₂]
        refine .above hb hhi ?_ ?_ ht
        · intro h1
          have := h.first_upper (by omega) hv (by omega) h1
          omega
        · intro h1
          have := h.center hkn (Or.inr ⟨by omega,h1⟩) (Or.inr hdir)
          unfold x
          omega
      have hpre (i) (hi' : i ≤ n) : Y+hi < (run s i).pos.2 :=
        Int.lt_of_not_ge (fun hh => he ⟨i,hi',hh⟩)
      have hl : hi = 0 := hh.resolve_right (fun h1 => by
        have := hpre n (by omega)
        rw [h.exit h1] at this
        omega)
      have hz₁ : drops X (Y+hi) s n = [] :=
        drops_empty (fun i hi' => Or.inr (by have := hpre (i+1) (by omega); omega))
      have hz₂ : drops X (Y-2) s n = [] :=
        drops_empty (fun j hj => Or.inl (by have := hpre j (by omega); omega))
      rw [hz₁,hz₂]
      exact ⟨t,.done,Or.inl ⟨hl,by omega⟩⟩
    have hm' := hm.play hh hb ⟨by omega,by omega⟩
    have h1 : 1 ≤ n := by omega
    obtain ⟨z,ht,hz⟩ := ih (n-1) (by omega) (h.skip h1) hm' (hv.step (by omega))
    rw [← run_add, show 1+(n-1)=n by omega] at hz
    refine ⟨z,?_,hz⟩
    have hz₁ : drops X (Y+hi) s 1 = [] := by
      change dropAt X (Y+hi) s = []
      exact ite_eq_right (by omega)
    have hz₂ : drops X (Y-2) s 1 = tickDrop hi t := hm.drop hm'
    rw [drops_split X (Y+hi) s h1,drops_split X (Y-2) s h1,hz₁,hz₂]
    exact .active hb ⟨by omega,by omega⟩ ht

end LangtonsAnt.StripTile
