import StripPair

/-!
# Excursions from an aligned middle cell in a three-column strip

Transform either edge of either half-strip into the right entrance of
a lower half-strip. A reflection complements the board, so this works
for arbitrary boards. The last returning excursion to each half-strip
is recorded by a single bit.
-/

namespace LangtonsAnt.StripRow
open StripTile

def signed (r : Bool) (x : Int) : Int := if r then x else -x

def point (r u : Bool) (p : Point) : Point :=
  (signed r p.1,signed (!u) p.2)

def dir (r u : Bool) : Direction → Direction
  | .east => if r then .east else .west
  | .west => if r then .west else .east
  | .north => if u then .south else .north
  | .south => if u then .north else .south

def tint (r u c : Bool) : Bool := if r = u then !c else c

def view (r u : Bool) (s : State) : State :=
  ⟨fun p => tint r u (s.board (point r u p)),point r u s.pos,dir r u s.dir⟩

private theorem twice (r u : Bool) (p : Point) :
    point r u (point r u p) = p := by
  cases r <;> cases u <;> simp [point,signed]

private theorem match_turn (r u b : Bool) (d : Direction) :
    turn (tint r u b) (dir r u d) = dir r u (turn b d) := by
  cases r <;> cases u <;> cases b <;> cases d <;> rfl

private theorem match_move (r u : Bool) (p : Point) (d : Direction) :
    move (point r u p) (dir r u d) = point r u (move p d) := by
  cases r <;> cases u <;> cases d <;> simp [move,point,dir,signed] <;> omega

private theorem match_flip (r u : Bool) (b : Board) (p : Point) :
    flip (fun x => tint r u (b (point r u x))) (point r u p) =
      fun x => tint r u (flip b p (point r u x)) := by
  funext x
  by_cases hx : x=point r u p
  · rw [hx,flip_same,twice,flip_same]
    cases r <;> cases u <;> simp [tint]
  have hn : point r u x ≠ p := fun h => hx ((twice r u x).symm.trans (congrArg _ h))
  rw [flip_other _ hx,flip_other _ hn]

theorem view_step (r u : Bool) (s : State) : step (view r u s) = view r u (step s) := by
  simp only [step,view,twice,match_turn,match_move,match_flip]

theorem view_run (r u : Bool) (s : State) (n : Nat) :
    run (view r u s) n = view r u (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,ih,view_step]; rfl

theorem view_axis (r u : Bool) (s : State) :
    axisParity (view r u s) = axisParity s := by
  cases hd : s.dir <;> cases r <;> cases u <;>
    simp [view,axisParity,weight,dir,hd,Direction.horizontal,point,signed] <;> omega

def Band (X : Int) (s : State) (n : Nat) : Prop :=
  ∀ i, i<n → X-1 ≤ (run s i).pos.1 ∧ (run s i).pos.1 ≤ X+1

def marks (X Y : Int) (r u : Bool) (s : State) (n : Nat) : List Bool :=
  drops (signed r X + 1) (signed (!u) Y - 1) (view r u s) n

theorem marks_add (X Y : Int) (r u : Bool) (s : State) (n k : Nat) :
    marks X Y r u s (n+k) = marks X Y r u s n ++ marks X Y r u (run s n) k := by
  unfold marks
  rw [drops_add,view_run]

variable {X Y : Int} {r u : Bool} {s : State} {n : Nat}

theorem marks_empty (h : ∀ i, i<n → (run s i).pos.2 ≠ Y) : marks X Y r u s n = [] := by
  apply drops_empty
  intro i hi
  left
  rw [view_run]
  have := h i hi
  cases u <;> simp [view,point,signed] <;> omega

theorem no_pair (hb : Band X s n) (ha : axisParity s = (X+Y)%2)
    (h₀ : s.pos.2 = Y) (h₁ : (run s n).pos.2 = Y) :
    marks X Y r u s n ≠ [true,true] := by
  apply no_right_pair
  · refine ⟨Or.inl rfl,?_,?_,?_,by intro he; contradiction⟩
    · rw [view_axis,ha]
      cases r <;> cases u <;> simp [signed] <;> omega
    · intro i hi
      rw [view_run]
      have := hb i hi
      cases r <;> simp [view,point,signed] <;> omega
    · intro _
      rw [view_run]
      simp [view,point,h₁]; omega
  · simp [view,point,h₀]; omega

theorem Band.front (h : Band X s n) {k : Nat} (hk : k ≤ n) : Band X s k :=
  fun i hi => h i (by omega)

theorem Band.tail (h : Band X s n) (k : Nat) : Band X (run s k) (n-k) := by
  intro i hi
  rw [← run_add]
  exact h _ (by omega)

theorem Band.join (h : Band X s n) {k : Nat} (hk : Band X (run s n) k) :
    Band X s (n+k) := by
  intro i hi
  by_cases he : i<n
  · exact h i he
  have := hk (i-n) (by omega)
  rw [← run_add,show n+(i-n)=i by omega] at this
  exact this

def side (r : Bool) (x : Int) : Int := if r then x+1 else x-1

/-- One departure and return, viewed only at this horizontal cut. -/
structure Trip (X Y : Int) (s : State) (n : Nat) (r u : Bool) : Prop where
  long : 2 ≤ n
  band : Band X s n
  src : s.pos = (X,Y)
  edge : (run s 1).pos = (side r X,Y)
  out : (run s 2).pos.2 = side u Y
  away : ∀ i, 2 ≤ i → i < n → (run s i).pos.2 ≠ Y
  dst : (run s n).pos.2 = Y

private theorem Trip.logs (h : Trip X Y s n r u) (b : Bool) :
    marks X Y b u s n = [decide (b=r)] ∧ marks X Y b (!u) s n = [] := by
  have rest (d : Bool) : marks X Y b d (run s 2) (n-2) = [] := by
    apply marks_empty
    intro i hi
    rw [← run_add]
    exact h.away _ (by omega) (by omega)
  have hn := h.long
  have he (d : Bool) : marks X Y b d s n = marks X Y b d s 2 := by
    rw [← show 2+(n-2)=n by omega,marks_add,rest,List.append_nil]
  rw [he,he]
  have hh := h.out
  have hf := h.edge
  have hs := h.src
  change (step (step s)).pos.2 = side u Y at hh
  change (step s).pos = (side r X,Y) at hf
  simp only [marks,drops,List.nil_append,dropAt,view_run,view_step,run_zero]
  cases u <;> cases r <;> cases b <;>
    simp [view,point,signed,side,hs,hf,hh,show -(Y+1) = -Y-1 by omega,
      show Y ≠ Y-1 by omega,show -Y ≠ -Y-1 by omega] <;> omega

def Seen (X Y : Int) (s : State) (r u : Bool) : Prop :=
  ∃ t k, run t k = s ∧ t.pos.2 = Y ∧ Band X t k ∧ marks X Y r u t k = [true]

abbrev Memory := Bool → Option Bool

def Valid (X Y : Int) (s : State) (mem : Memory) : Prop :=
  ∀ d b, mem d = some b → Seen X Y s b d

def remember (mem : Memory) (u r : Bool) : Memory :=
  fun d => if d=u then some r else mem d

variable {mem : Memory}

theorem Trip.allowed (h : Trip X Y s n r u) (ha : axisParity s = (X+Y)%2)
    (hm : Valid X Y s mem) : mem u ≠ some r := by
  intro he
  obtain ⟨t,k,rfl,h₀,hb,hl⟩ := hm u r he
  have ht := (axisParity_run t k).symm.trans ha
  apply no_pair (r:=r) (u:=u) (hb.join h.band) ht h₀ (by rw [run_add]; exact h.dst)
  rw [marks_add,hl,(h.logs r).1,decide_eq_true rfl]
  rfl

theorem Trip.advance (h : Trip X Y s n r u) (hm : Valid X Y s mem) :
    Valid X Y (run s n) (remember mem u r) := by
  intro d b hd
  unfold remember at hd
  by_cases he : d=u
  · rw [ite_eq_left he] at hd
    obtain rfl := Option.some.inj hd
    subst d
    exact ⟨s,n,rfl,congrArg Prod.snd h.src,h.band,by rw [(h.logs _).1,decide_eq_true rfl]⟩
  rw [ite_eq_right he] at hd
  obtain ⟨t,k,rfl,h₀,hb,hl⟩ := hm d b hd
  have hn : d = !u := by cases d <;> cases u <;> first | rfl | contradiction
  refine ⟨t,k+n,run_add ..,h₀,hb.join h.band,?_⟩
  rw [marks_add,hl,hn,(h.logs b).2]
  rfl

end LangtonsAnt.StripRow
