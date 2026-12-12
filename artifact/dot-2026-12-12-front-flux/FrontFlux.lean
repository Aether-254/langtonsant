import LangtonsAnt

/-!
# Exact flux through a previously white column

Watch an east arrival on X until the first crossing to X+1 at height Y.
In between, any number of arbitrarily long excursions to the west is allowed.
All that is required initially is that *this one column* be white.

Give a black cell at height y the sign + for y-Y odd and - for y-Y even.
For any integer weight f, the signed sum of f on the remaining black cells
is the sum of upward differences of f on the vertical attempts on X, plus
a single endpoint term ±2f(Y). This is a finite identity: no restriction
on the rest of the (possibly infinite) board and no global summability.
-/

namespace LangtonsAnt.FrontFlux

def Covers (b : Board) (X : Int) (rows : List Int) : Prop :=
  ∀ y, b (X,y) = true → y ∈ rows

def signed (Y : Int) (f : Int → Int) (y : Int) : Int :=
  if (y-Y)%2 = 0 then -f y else f y

def residue (b : Board) (X Y : Int) (f : Int → Int) (rows : List Int) : Int :=
  (rows.map fun y => if b (X,y) then signed Y f y else 0).sum

private def change (X Y : Int) (f : Int → Int) (q : State) : Int :=
  if q.pos.1 = X then
    if q.board q.pos then -signed Y f q.pos.2 else signed Y f q.pos.2
  else 0

private theorem residue_cons (b : Board) (X Y : Int) (f : Int → Int)
    (y : Int) (rows : List Int) :
    residue b X Y f (y::rows) =
      (if b (X,y) then signed Y f y else 0) + residue b X Y f rows := by
  simp only [residue,List.map_cons,List.sum_cons]

private theorem residue_same {u v : Board} {X : Int} {rows : List Int}
    (h : ∀ y ∈ rows, u (X,y) = v (X,y)) (Y : Int) (f : Int → Int) :
    residue u X Y f rows = residue v X Y f rows := by
  induction rows with
  | nil => rfl
  | cons y rows ih =>
    rw [residue_cons,residue_cons,h y (by simp),ih (fun j hj => h j (by simp [hj]))]

private theorem residue_white {b : Board} {X : Int} {rows : List Int}
    (h : ∀ y ∈ rows, b (X,y) = false) (Y : Int) (f : Int → Int) :
    residue b X Y f rows = 0 := by
  induction rows with
  | nil => rfl
  | cons y rows ih =>
    rw [residue_cons,h y (by simp),ih (fun j hj => h j (by simp [hj]))]
    rfl

private theorem residue_step {X : Int} {q : State} {rows : List Int}
    (hn : rows.Nodup) (hv : q.pos.1 = X → q.pos.2 ∈ rows)
    (Y : Int) (f : Int → Int) :
    residue (step q).board X Y f rows = residue q.board X Y f rows + change X Y f q := by
  by_cases hx : q.pos.1 = X
  · have hmem := hv hx
    have eq (y : Int) (h : y ≠ q.pos.2) : (step q).board (X,y) = q.board (X,y) :=
      flip_other _ (fun he => h (congrArg Prod.snd he))
    have hs : (step q).board (X,q.pos.2) = !q.board q.pos := by
      rw [← hx]
      exact flip_same _ _
    have hb : q.board (X,q.pos.2) = q.board q.pos := by rw [← hx]
    clear hv
    induction rows with
    | nil => contradiction
    | cons y rows ih =>
      rw [residue_cons,residue_cons]
      obtain ⟨hny,hns⟩ := List.nodup_cons.mp hn
      by_cases hy : y = q.pos.2
      · subst y
        have htail := residue_same (rows := rows)
          (fun j hj => eq j (fun h => hny (h ▸ hj))) Y f
        rw [hs,hb,htail]
        unfold change
        cases q.board q.pos <;> simp [hx] <;> omega
      · have ht := List.mem_cons.mp hmem
        rw [eq y hy, ih hns (ht.resolve_left (Ne.symm hy))]
        omega
  · have h := residue_same (rows := rows) (u := (step q).board) (v := q.board)
      (X := X) (fun y _ => flip_other _ (fun he => hx (congrArg Prod.fst he).symm)) Y f
    rw [h]
    simp [change,hx]

private def total (s : State) (n : Nat) (g : State → Int) : Int :=
  ((List.range n).map fun i => g (run s i)).sum

private theorem total_succ (s : State) (n : Nat) (g : State → Int) :
    total s (n+1) g = total s n g + g (run s n) := by
  simp [total,List.range_succ]

private theorem residue_total {s : State} {X : Int} (hw : ∀ y, s.board (X,y) = false)
    (n : Nat) {rows : List Int} (hn : rows.Nodup) (hc : Covers (run s n).board X rows)
    (Y : Int) (f : Int → Int) :
    residue (run s n).board X Y f rows = total s n (change X Y f) := by
  induction n generalizing rows with
  | zero => exact residue_white (fun y _ => hw y) Y f
  | succ n ih =>
    let q := run s n
    let more := if q.pos.2 ∈ rows then rows else q.pos.2::rows
    have hmore : ∀ y ∈ rows, y ∈ more := by
      intro y hy
      unfold more
      split <;> simp [hy]
    have hn' : more.Nodup := by
      unfold more
      split
      · exact hn
      · exact List.nodup_cons.mpr ⟨by assumption,hn⟩
    have hv : q.pos.2 ∈ more := by unfold more; split <;> simp_all
    have hc' : Covers q.board X more := by
      intro y hy
      by_cases he : (X,y) = q.pos
      · rw [show y=q.pos.2 from congrArg Prod.snd he]
        exact hv
      · apply hmore
        apply hc
        change flip q.board q.pos (X,y) = true
        rw [flip_other _ he,hy]
    have hres : residue (step q).board X Y f more = residue (step q).board X Y f rows := by
      unfold more
      split
      · rfl
      · rename_i h
        have hz : (step q).board (X,q.pos.2) = false := by
          cases he : (step q).board (X,q.pos.2)
          · rfl
          · exact False.elim (h (hc _ he))
        rw [residue_cons,hz]
        simp
    rw [run_succ,← hres,residue_step hn' (fun _ => hv),total_succ,ih hn' hc']

/-- An attempt starts on this column with the ant facing east. -/
def attempt (X : Int) (q : State) : Bool := decide (q.pos.1 = X ∧ q.dir = .east)

/-- Upper endpoint of the unit vertical edge of the attempt. -/
def edge (q : State) : Int :=
  if q.board q.pos then q.pos.2+1 else q.pos.2

def gain (X : Int) (f : Int → Int) (q : State) : Int :=
  if attempt X q then f (edge q) - f (edge q - 1) else 0

private def carry (X : Int) (f : Int → Int) (q : State) : Int :=
  if q.pos.1 = X then
    match q.dir with
    | .north => -f q.pos.2
    | .south => f q.pos.2
    | _ => 0
  else 0

private theorem interior {q : State} {X Y : Int}
    (hp : axisParity q = (X+Y+2)%2)
    (he : q.pos.1 = X → q.dir ≠ .west) (hn : (step q).pos.1 ≤ X) (f : Int → Int) :
    change X Y f q + carry X f q = gain X f q + carry X f (step q) := by
  by_cases hx : q.pos.1 = X
  · have ha := he hx
    have hpar : (q.pos.2-Y)%2 = 0 ↔ q.dir.horizontal = false := by
      unfold axisParity weight at hp
      cases h : q.dir.horizontal <;> simp [h] at hp ⊢ <;> omega
    cases hd : q.dir <;> cases hc : q.board q.pos <;>
      simp [carry,gain,attempt,edge,change,signed,step,move,turn,hpar,
        Direction.horizontal,Direction.right,Direction.left,hx,hd,hc] at ha hn ⊢ <;> omega
  · have hz : carry X f (step q) = 0 := by
      cases hd : q.dir <;> cases hc : q.board q.pos <;>
        simp [carry,step,move,turn,Direction.right,Direction.left,hx,hd,hc]
    rw [hz]
    simp [change,carry,gain,attempt,hx]

def correction (b : Board) (X Y : Int) (f : Int → Int) : Int :=
  if b (X,Y) then -2*f Y else 2*f Y

private theorem terminal {q : State} {X Y : Int} (hx : q.pos.1 ≤ X)
    (hn : (step q).pos = (X+1,Y)) (f : Int → Int) :
    change X Y f q + carry X f q =
      gain X f q + correction (step q).board X Y f := by
  have h : q.pos = (X,Y) ∧ (step q).dir = .east := by
    have hm : move q.pos (step q).dir = (X+1,Y) := hn
    cases hd : (step q).dir <;> rw [hd] at hm <;>
      simp [move,Prod.ext_iff] at hm ⊢ <;> omega
  have hb : (step q).board (X,Y) = !q.board q.pos := by
    rw [← h.1]
    exact flip_same _ _
  unfold correction
  rw [hb]
  have hd := h.2
  cases hq : q.dir <;> cases hc : q.board (X,Y) <;>
    simp [step,turn,Direction.right,Direction.left,change,carry,gain,attempt,signed,h.1,hq,hc] at hd ⊢ <;> omega

/-- No condition is imposed west of X, east of X, or after the arrival. -/
structure Crossing (s : State) (n : Nat) (X Y : Int) : Prop where
  start : s.pos.1 = X
  facing : s.dir = .east
  white : ∀ y, s.board (X,y) = false
  first : ∀ k, k < n → (run s k).pos.1 ≤ X
  arrive : (run s n).pos = (X+1,Y)

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

theorem arrival (h : Crossing s n X Y) : (run s n).dir = .east := by
  have ha := h.arrive
  cases n with
  | zero =>
    rw [run_zero] at ha
    have := h.start
    rw [ha] at this
    omega
  | succ n =>
    have hp := h.first n (by omega)
    have hm : move (run s n).pos (run s (n+1)).dir = (X+1,Y) := ha
    cases hd : (run s (n+1)).dir <;> rw [hd] at hm <;> simp [move] at hm ⊢ <;> omega

private theorem no_west (h : Crossing s n X Y) (k : Nat) (hk : k < n)
    (hx : (run s k).pos.1 = X) : (run s k).dir ≠ .west := by
  cases k with
  | zero => simp [h.facing]
  | succ k =>
    have hp := h.first k (by omega)
    have hm : (move (run s k).pos (run s (k+1)).dir).1 = X := hx
    intro he
    rw [he] at hm
    simp [move] at hm
    omega

private theorem interior_total (h : Crossing s n X Y) (k : Nat) (hk : k < n)
    (f : Int → Int) :
    total s k (change X Y f) = total s k (gain X f) + carry X f (run s k) := by
  induction k with
  | zero => simp [total,carry,h.facing]
  | succ k ih =>
    have hp : axisParity (run s k) = (X+Y+2)%2 := by
      rw [axisParity_run,← axisParity_run s n,axisParity,h.arrive,h.arrival]
      simp [weight,Direction.horizontal]
      omega
    have hg := interior hp (h.no_west k (by omega)) (h.first (k+1) hk) f
    rw [total_succ,total_succ,ih (by omega),run_succ]
    omega

/-- Discrete integration by parts across the front. Each failed attempt
contributes one upward difference, and the last contributes that same
difference plus a signed endpoint correction. -/
theorem flux (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows) (f : Int → Int) :
    residue (run s n).board X Y f rows =
    ((List.range n).map (fun i => gain X f (run s i))).sum +
      correction (run s n).board X Y f := by
  rw [residue_total h.white n hn hc]
  change total s n _ = total s n _ + _
  cases n with
  | zero =>
    have ha := h.arrive
    rw [run_zero] at ha
    have := h.start
    rw [ha] at this
    omega
  | succ n =>
    have ht := terminal (q := run s n) (h.first n (by omega)) h.arrive f
    rw [total_succ,total_succ,h.interior_total n (by omega),run_succ]
    omega

end Crossing

/-- Number of approaches whose vertical edge passes the test. -/
def hits (s : State) (n : Nat) (X : Int) (test : Int → Bool) : Nat :=
  (List.range n).countP (fun i => attempt X (run s i) && test (edge (run s i)))

def attempts (s : State) (n : Nat) (X : Int) : Nat :=
  hits s n X (fun _ => true)

def edgeCount (s : State) (n : Nat) (X r : Int) : Nat :=
  hits s n X (fun y => decide (y = r))

/-- Height-cut weight normalized to vanish at the final height Y. -/
def cut (Y r y : Int) : Int :=
  (if r ≤ y then 1 else 0) - (if r ≤ Y then 1 else 0)

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

private theorem mass_count (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows) (f : Int → Int)
    (test : Int → Bool) (hg : ∀ y, f y - f (y-1) = if test y then 1 else 0) :
    residue (run s n).board X Y f rows =
    (hits s n X test : Int) + correction (run s n).board X Y f := by
  rw [h.flux hn hc]
  unfold hits
  congr 1
  generalize List.range n = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons,gain,hg]
    cases attempt X (run s i) <;> cases test (edge (run s i)) <;> simp <;> omega

/-- The signed black count on the whole column is +2 or -2.
The last cell's residual color chooses which. -/
theorem imbalance (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows) :
    residue (run s n).board X Y (fun _ => 1) rows =
      if (run s n).board (X,Y) then -2 else 2 := by
  rw [h.mass_count hn hc _ (fun _ => false) (by intro y; simp)]
  simp [hits,correction]

/-- The first signed moment recovers the exact number of attempts. -/
theorem moment (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows) :
    residue (run s n).board X Y (fun y => y-Y) rows = (attempts s n X : Int) := by
  rw [h.mass_count hn hc _ (fun _ => true) (by intro y; simp; omega)]
  simp [correction,attempts]

/-- The signed tail across every cut recovers the entire vertical-edge
histogram, not just a bound on it. For r>Y this is the signed upper tail;
for r≤Y it is the negative of the signed lower tail. -/
theorem cut_flux (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows) (r : Int) :
    residue (run s n).board X Y (cut Y r) rows = (edgeCount s n X r : Int) := by
  have hg (y : Int) : cut Y r y - cut Y r (y-1) = if decide (y=r) then 1 else 0 := by
    simp only [cut, decide_eq_true_eq]
    repeat' first | split | omega
  rw [h.mass_count hn hc _ _ hg]
  simp [correction,cut,edgeCount]

theorem cut_nonnegative (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows) (r : Int) :
    0 ≤ residue (run s n).board X Y (cut Y r) rows := by
  rw [h.cut_flux hn hc]
  omega

end Crossing

private def lag (X : Int) (q : State) : Nat :=
  if q.pos.1 = X then (if q.dir.horizontal then 0 else 3)
  else if q.dir.horizontal then 2 else 1

private theorem lag_step (X : Int) (q : State) :
    4 * (if attempt X q then 1 else 0) + lag X q ≤ 1 + lag X (step q) := by
  cases hd : q.dir <;> cases hc : q.board q.pos <;>
    simp [lag,attempt,step,move,turn,Direction.horizontal,Direction.right,Direction.left,hd,hc] <;>
    repeat' first | split | omega

private theorem lag_total (X : Int) (s : State) (n : Nat) :
    4*attempts s n X + lag X s ≤ n + lag X (run s n) := by
  induction n with
  | zero => simp [attempts,hits]
  | succ n ih =>
    have he : attempts s (n+1) X = attempts s n X + if attempt X (run s n) then 1 else 0 := by
      simp [attempts,hits,List.range_succ,List.countP_append]
    have ht := lag_step X (run s n)
    rw [he,run_succ]
    omega

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

/-- Such a row support always exists, even for an infinite initial board. -/
theorem support (h : Crossing s n X Y) :
    ∃ rows : List Int, rows.Nodup ∧ Covers (run s n).board X rows := by
  suffices aux : ∀ k, ∃ rows : List Int, rows.Nodup ∧ Covers (run s k).board X rows from aux n
  intro k
  induction k with
  | zero =>
    refine ⟨[],List.nodup_nil,?_⟩
    intro y hy
    rw [run_zero,h.white] at hy
    contradiction
  | succ k ih =>
    obtain ⟨rows,hn,hc⟩ := ih
    let q := run s k
    have hm (y : Int) (hy : (run s (k+1)).board (X,y) = true) :
        y = q.pos.2 ∨ y ∈ rows := by
      by_cases he : (X,y) = q.pos
      · exact Or.inl (congrArg Prod.snd he)
      · change flip q.board q.pos (X,y) = true at hy
        rw [flip_other _ he] at hy
        exact Or.inr (hc y hy)
    by_cases he : q.pos.2 ∈ rows
    · refine ⟨rows,hn,?_⟩
      intro y hy
      rcases hm y hy with rfl | ht
      · exact he
      · exact ht
    · exact ⟨q.pos.2::rows,List.nodup_cons.mpr ⟨he,hn⟩,fun y hy => List.mem_cons.mpr (hm y hy)⟩

/-- The first arrival costs two steps; each repeated attempt costs at
least four more, including the westward return. -/
theorem attempt_bound (h : Crossing s n X Y) : 4*attempts s n X ≤ n+2 := by
  have hl := lag_total X s n
  have h0 : lag X s = 0 := by simp [lag,h.start,h.facing,Direction.horizontal]
  have h1 : lag X (run s n) = 2 := by simp [lag,h.arrive,h.arrival,Direction.horizontal]; omega
  omega

theorem moment_bound (h : Crossing s n X Y) {rows : List Int}
    (hn : rows.Nodup) (hc : Covers (run s n).board X rows) :
    4 * residue (run s n).board X Y (fun y => y-Y) rows ≤ (n:Int)+2 := by
  rw [h.moment hn hc]
  have := h.attempt_bound
  omega

end Crossing

private theorem single {b : Board} {X Y a : Int} {rows : List Int} {f : Int → Int}
    (hn : rows.Nodup) (ha : a ∈ rows) (hb : b (X,a) = true)
    (hz : ∀ y, y ≠ a → b (X,y) = true → f y = 0) :
    residue b X Y f rows = signed Y f a := by
  have hzero (y : Int) (hy : y ≠ a) :
      (if b (X,y) then signed Y f y else 0) = 0 := by
    split
    · rename_i hc
      simp [signed,hz y hy hc]
    · rfl
  have aux (xs : List Int) (hx : a ∉ xs) : residue b X Y f xs = 0 := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.mem_cons,not_or] at hx
      rw [residue_cons,hzero y (Ne.symm hx.1),ih hx.2]
      rfl
  induction rows with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨hny,hns⟩ := List.nodup_cons.mp hn
    rw [residue_cons]
    rcases List.mem_cons.mp ha with he | hy
    · subst y
      rw [hb,aux ys hny]
      simp
    · rw [hzero y (fun he => hny (he ▸ hy)),ih hns hy]
      simp

namespace Crossing

variable {s : State} {n : Nat} {X Y : Int}

/-- The topmost remaining black cell above the exit is on an odd
offset, and its lower edge was used exactly once on this front. -/
theorem top (h : Crossing s n X Y) {a : Int} (ha : Y < a)
    (hb : (run s n).board (X,a) = true)
    (hm : ∀ y, (run s n).board (X,y) = true → y ≤ a) :
    (a-Y)%2 = 1 ∧ edgeCount s n X a = 1 := by
  obtain ⟨rows,hn,hc⟩ := h.support
  have hcut := h.cut_flux hn hc a
  rw [single hn (hc a hb) hb] at hcut
  · unfold signed cut at hcut
    split at hcut <;> simp [show ¬ a ≤ Y by omega] at hcut <;> omega
  · intro y hy he
    have := hm y he
    simp [cut,show ¬ a ≤ y by omega,show ¬ a ≤ Y by omega]

/-- Dually, the lowest remaining black cell below the exit is on an
even offset and the edge above it was used exactly once. -/
theorem bottom (h : Crossing s n X Y) {a : Int} (ha : a < Y)
    (hb : (run s n).board (X,a) = true)
    (hm : ∀ y, (run s n).board (X,y) = true → a ≤ y) :
    (a-Y)%2 = 0 ∧ edgeCount s n X (a+1) = 1 := by
  obtain ⟨rows,hn,hc⟩ := h.support
  have hcut := h.cut_flux hn hc (a+1)
  rw [single hn (hc a hb) hb] at hcut
  · unfold signed cut at hcut
    split at hcut <;> simp [show a+1 ≤ Y by omega,show ¬ a+1 ≤ a by omega] at hcut <;> omega
  · intro y hy he
    have := hm y he
    simp [cut,show a+1 ≤ y by omega,show a+1 ≤ Y by omega]

end Crossing

end LangtonsAnt.FrontFlux
