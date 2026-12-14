import RidgeShift
import RidgeTrace
import HammingCorner

/-!
# A clean two-row rim is impossible

One corner visit starts a sweep to the right. No visit to the opposite
corner is assumed. The interior cells of the first row and the
second row up to (but not including) the opposite end are restored.
-/
namespace LangtonsAnt.Ridge.Tape

variable (L : Tape)

structure Side (a b y : Int) : Prop where
  width : a+2 ≤ b
  entry : ∃ t, L.At (a,y) t
  floor : ∀ x, a≤x → x≤b → ∀ t, L.At (x,y) t → (L.read t).south=false
  west0 : ∀ t, L.At (a,y) t → (L.read t).west=false
  west1 : ∀ t, L.At (a,y+1) t → (L.read t).west=false
  east1 : ∀ t, L.At (b,y+1) t → (L.read t).west=true
  lower : ∀ x, a<x → x<b → L.Restored (x,y)
  upper : ∀ x, a≤x → x<b → L.Restored (x,y+1)

theorem begin_hook {a b y : Int} (s : L.Side a b y) :
    ∃ i j, L.Hook (a+1,y+1) i j := by
  obtain ⟨t,ht⟩ := s.entry
  have hab := s.width
  have hl := (L.east ht (s.west0 _ ht)).1
  have hu := (L.up ht (s.floor _ (by omega) (by omega) _ ht)).1
  have hi := L.up hl (s.floor _ (by omega) (by omega) _ hl)
  have hj := L.east hu (s.west1 _ hu)
  let d := L.drift (a,y)
  rw [L.drift_right,show t-L.drift (a,y)+ -L.drift (a,y)=t-2*d by unfold d;omega] at hi
  rw [show L.drift (a,y+1) = -L.drift (a,y) by have := L.drift_down a y;omega,
    show t+L.drift (a,y)- -L.drift (a,y)=t+2*d by unfold d;omega] at hj
  refine ⟨t-2*d,t+2*d,L.hook_of hi.1 hj.1 ?_ hi.2 hj.2 ?_⟩
  · rw [L.axis_right,L.axis_up,Bool.not_not]
    cases hh : L.axis (a,y)
    · exact Or.inr ⟨rfl,by have hd : d= -1 := L.drift_false hh;omega⟩
    · exact Or.inl ⟨rfl,by have hd : d=1 := L.drift_true hh;omega⟩
  · intro u h
    have hd : d=1 ∨ d= -1 := by
      cases hh : L.axis (a,y)
      · exact Or.inr (L.drift_false hh)
      · exact Or.inl (L.drift_true hh)
    have hh : u=t-d ∨ u=t ∨ u=t+d := by unfold Inside at h;omega
    rcases hh with he|he|he
    · have hp : (L.read u).pos=(a+1,y) := by rw [he];exact hl
      unfold At;rw [hp];simp <;> omega
    · have hp : (L.read u).pos=(a,y) := by rw [he];exact ht
      unfold At;rw [hp];simp <;> omega
    · have hp : (L.read u).pos=(a,y+1) := by rw [he];exact hu
      unfold At;rw [hp];simp <;> omega

structure Pass (x y : Int) : Prop where
  low : L.Once (L.Hit (x,y) true true)
  high : L.Pair (L.Hit (x,y+1) true true)
  hooked : ∃ i j, L.Hook (x,y+1) i j

theorem begin_pass {a b y : Int} (s : L.Side a b y) : L.Pass (a+1) y := by
  have hab := s.width
  obtain ⟨hw,hs⟩ := L.corner s.entry s.west0 (s.floor _ (by omega) (by omega))
  have htop : L.Once (L.Hit (a,y+1) false true) := L.once_cross hs
  have he := L.wall (h := false) (a := true) (c := false)
    (s.upper a (by omega) (by omega)) s.west1 htop
  have hh : L.Pair (L.Hit (a,y+1) true false) := he.2
  exact ⟨L.once_cross hw,L.pair_cross hh,L.begin_hook s⟩

theorem progress {a b y x : Int} (s : L.Side a b y) (ha : a<x) (hb : x<b)
    (hp : L.Pass x y) : x+1<b ∧ L.Pass (x+1) y := by
  have hlow := L.wall (h := true) (a := true) (c := false)
    (s.lower x ha hb) (s.floor _ (by omega) (by omega)) hp.low
  obtain ⟨i,j,hk⟩ := hp.hooked
  have htop : L.Restored (x,y+1) := s.upper x (by omega) hb
  have hu : L.Pair (L.Hit (x,y) false false) := hlow.2
  have hf := L.hook_flat hk htop hp.high (L.pair_cross hu)
  obtain ⟨l,u,hc⟩ := L.carry hk htop hf hp.low
  have ht := L.trip hc (s.floor _ (by omega) (by omega))
  have hn : x+1≠b := by
    intro he
    exact L.terminal hf hc ht (by rw [he];exact s.east1)
  exact ⟨by omega,L.once_cross hlow.1,L.pair_cross (hf.outside true),⟨_,_,L.advance hc ht⟩⟩

theorem no_side (a b y : Int) : ¬ L.Side a b y := by
  intro s
  have onward (m : Nat) : a+1+(m:Int) < b ∧ L.Pass (a+1+m) y := by
    induction m with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero]
      exact ⟨by have := s.width;omega,L.begin_pass s⟩
    | succ m ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      exact L.progress s (by omega) ih.1 ih.2
  have := (onward (b-a).toNat).1
  omega

end LangtonsAnt.Ridge.Tape

/-!
# The rim test needs only endpoint board differences

Neither bounds on the head nor an empty half-plane at the beginning
are assumed. Closure of the pose lets us absorb both endpoint marks
of the trace-hull certificate.
-/
namespace LangtonsAnt.Ridge.Return
open Hamming

variable (R : Return)

def Changed (p : Point) := R.s.board p ≠ (run R.s R.n).board p

theorem visited {p : Point} (hp : R.Changed p) : ∃ i, R.tape.At p i := by
  apply Classical.byContradiction
  intro he
  apply hp
  symm
  apply TraceHull.untouched
  intro i hi hu
  exact he ⟨i,(R.at_iff _ _).mpr (by rwa [R.state_nat hi])⟩

theorem domination (r : Direction) (i : Int) :
    ∃ q, Quadrant r (R.state i).pos q ∧ R.Changed q := by
  obtain ⟨j,_,hx,hy,hm⟩ := TraceHull.orthant R.s R.n (R.index i)
    (Nat.le_of_lt (R.bounds i).2) r
  have ha : Quadrant r (R.state i).pos (run R.s j).pos := ⟨hx,hy⟩
  rcases hm with he|he|he
  · obtain ⟨q,hq,hc⟩ := quadrant_change R.pos R.head R.dir r
    rw [he] at ha
    exact ⟨q,⟨Int.le_trans ha.1 hq.1,Int.le_trans ha.2 hq.2⟩,hc⟩
  · obtain ⟨q,hq,hc⟩ := quadrant_change R.pos R.head R.dir r
    rw [he,R.head] at ha
    exact ⟨q,⟨Int.le_trans ha.1 hq.1,Int.le_trans ha.2 hq.2⟩,hc⟩
  · exact ⟨_,ha,he⟩

theorem cap {a b y : Int}
    (hl : ∀ p, R.Changed p → y≤p.2)
    (hw : ∀ p, R.Changed p → p.2≤y+1 → a≤p.1 ∧ p.1≤b)
    {p : Point} {i : Int} (hi : R.tape.At p i) :
    y≤p.2 ∧ (p.2≤y+1 → a≤p.1 ∧ p.1≤b) := by
  obtain ⟨u,hu,hcu⟩ := R.domination .south i
  obtain ⟨v,hv,hcv⟩ := R.domination .west i
  have he := (R.at_iff p i).mp hi
  rw [he] at hu hv
  simp only [Quadrant,rotatePoint] at hu hv
  have := hl u hcu
  refine ⟨by omega,fun ht => ?_⟩
  have := hw u hcu (by omega)
  have := hw v hcv (by omega)
  omega

/-- An exposed bottom row of the difference set must pay an additional
mark on one of its two lowest rows, to the left of the right endpoint. -/
theorem exposed {a b y : Int} (hab : a+2 ≤ b)
    (he : R.Changed (a,y))
    (hl : ∀ p, R.Changed p → y≤p.2)
    (hw : ∀ p, R.Changed p → p.2≤y+1 → a≤p.1 ∧ p.1≤b) :
    (∃ x, a<x ∧ x<b ∧ R.Changed (x,y)) ∨
    (∃ x, a≤x ∧ x<b ∧ R.Changed (x,y+1)) := by
  apply Classical.byContradiction
  intro hn
  have noWest {v : Int} (hv : v ≤ y+1) (t : Int) (ht : R.tape.At (a,v) t) :
      (R.tape.read t).west=false := by
    cases hc : (R.tape.read t).west with
    | false => rfl
    | true =>
      have ha := R.tape.step_hit (h := true) (a := true) ⟨ht,hc⟩
      have hx := (R.cap hl hw ha).2 hv
      simp [adj] at hx <;> omega
  apply R.tape.no_side a b y
  refine ⟨hab,R.visited he,?_,noWest (by omega),noWest (by omega),?_,?_,?_⟩
  · intro x _ _ t ht
    cases hc : (R.tape.read t).south with
    | false => rfl
    | true =>
      have ha := R.tape.step_hit (h := false) (a := true) ⟨ht,hc⟩
      have hx := (R.cap hl hw ha).1
      simp [adj] at hx <;> omega
  · intro t ht
    cases hc : (R.tape.read t).west with
    | true => rfl
    | false =>
      have ha := R.tape.step_hit (h := true) (a := false) ⟨ht,hc⟩
      have hx := (R.cap hl hw ha).2 (Int.le_refl _)
      simp [adj] at hx <;> omega
  · intro x ha hb
    exact R.restored (Classical.byContradiction (fun hc => hn (Or.inl ⟨x,ha,hb,hc⟩)))
  · intro x ha hb
    exact R.restored (Classical.byContradiction (fun hc => hn (Or.inr ⟨x,ha,hb,hc⟩)))

end LangtonsAnt.Ridge.Return

/-!
# Same pose and at most five changed cells

Stripe pairing works even on the stripes containing the head, since
the two head terms cancel exactly. Two occupied columns and two
occupied rows are the only possibility. The exposed-rim obstruction
then forces one of the two spans to be one.
-/
namespace LangtonsAnt.Ridge.Return
open BoardTrace

variable (R : Return)

private theorem isolated_sum (xs : List Point) (p : Point) (f : Point → Int)
    (hd : xs.Nodup) (hf : ∀ q, q ≠ p → f q = 0) :
    (xs.map f).sum = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.sum_cons,ih hn]
    by_cases he : x = p
    · subst x;simp [hx]
    · simp [hf x he,Ne.symm he]

theorem partner (b : Bool) {p : Point} (hp : R.Changed p) :
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ R.Changed q := by
  unfold Changed at hp ⊢
  apply Classical.byContradiction
  intro h
  obtain ⟨xs,hd,hc⟩ := run_cover R.s R.n
  have hv := isolated_sum xs p (dye b (coord b p) R.s.board (run R.s R.n).board) hd (by
    intro q hq
    by_cases he : coord b q = coord b p
    · have hz : R.s.board q = (run R.s R.n).board q :=
        Classical.byContradiction fun hh => h ⟨q,hq,he,hh⟩
      simp [dye,change,hz]
    · simp [dye,delta,he])
  rw [ite_eq_left (hc p hp)] at hv
  have hodd : stripe b (coord b p) R.s.board (run R.s R.n).board xs % 2 = 1 := by
    rw [stripe,hv]
    rcases checkerSign_eq_one_or_neg_one p with hs | hs <;>
      cases hx : R.s.board p <;> cases hy : (run R.s R.n).board p <;>
      simp [dye,change,delta,hs,hx,hy] at hp ⊢
  have hs := stripe_run b (coord b p) R.s R.n hd hc
  have hhead : ray b (coord b p) (run R.s R.n) = ray b (coord b p) R.s := by
    simp only [ray,headPotY,headPot,R.head,R.dir]
  omega

private theorem separated {p q : Point} {b : Bool} {xs : List Point}
    (hn : q≠p) (he : coord b q=coord b p)
    (hf : ∀ t ∈ xs, coord b t ≠ coord b p) (hd : xs.Nodup) :
    (p::q::xs).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h => hf q h he,hd⟩⟩
  intro hp
  rcases List.mem_cons.mp hp with h|h
  · exact hn h.symm
  · exact hf p h rfl

theorem two_lines {xs : List Point} (hc : ∀ p, R.Changed p → p ∈ xs) (hl : xs.length ≤ 5)
    {p q : Point} (b : Bool) (hp : R.Changed p) (hq : R.Changed q)
    (hn : coord b p ≠ coord b q) :
    ∀ r, R.Changed r → coord b r=coord b p ∨ coord b r=coord b q := by
  intro r hr
  apply Classical.byContradiction
  intro hh
  obtain ⟨u,hu,eu,cu⟩ := R.partner b hp
  obtain ⟨v,hv,ev,cv⟩ := R.partner b hq
  obtain ⟨w,hw,ew,cw⟩ := R.partner b hr
  have hd₁ : [r,w].Nodup := separated hw ew (by simp) (by simp)
  have hd₂ : [q,v,r,w].Nodup := separated hv ev (by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> omega) hd₁
  have hd₃ : [p,u,q,v,r,w].Nodup := separated hu eu (by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> omega) hd₂
  have hs : [p,u,q,v,r,w] ⊆ xs := by
    intro t ht
    apply hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have ha : 6 ≤ xs.length := hd₃.length_le_of_subset hs
  omega

theorem corners {xs : List Point} (hc : ∀ p, R.Changed p → p ∈ xs) (hl : xs.length ≤ 5) :
    ∃ a b y z : Int, a<b ∧ y<z ∧
      ∀ p : Point, R.Changed p ↔ (p.1=a ∨ p.1=b) ∧ (p.2=y ∨ p.2=z) := by
  obtain ⟨⟨x,y⟩,_,hp⟩ := Hamming.quadrant_change R.pos R.head R.dir .north
  change R.Changed (x,y) at hp
  obtain ⟨⟨u,v⟩,hu,hv,hq⟩ := R.partner true hp
  change v=y at hv
  subst v
  have hxu : x≠u := fun e => hu (Prod.ext e.symm rfl)
  obtain ⟨⟨w,z⟩,hz,hw,hr⟩ := R.partner false hp
  change w=x at hw
  subst w
  have hyz : y≠z := fun e => hz (Prod.ext rfl e.symm)
  have hx := R.two_lines hc hl false hp hq hxu
  have hy := R.two_lines hc hl true hp hr hyz
  obtain ⟨⟨i,j⟩,hn,hi,hs⟩ := R.partner false hq
  change i=u at hi
  subst i
  have hj : j≠y := fun e => hn (Prod.ext rfl e)
  have he : j=z := (hy _ hs).resolve_left hj
  subst j
  refine ⟨min x u,max x u,min y z,max y z,by omega,by omega,?_⟩
  rintro ⟨i,j⟩
  change R.Changed (i,j) ↔ (i=min x u ∨ i=max x u) ∧ (j=min y z ∨ j=max y z)
  constructor
  · intro hh
    have xi : i=x ∨ i=u := hx _ hh
    have yj : j=y ∨ j=z := hy _ hh
    omega
  · intro hh
    have xi : i=x ∨ i=u := by omega
    have yj : j=y ∨ j=z := by omega
    rcases xi with rfl|rfl <;> rcases yj with rfl|rfl <;> assumption

theorem thin {xs : List Point} (hc : ∀ p, R.Changed p → p ∈ xs) (hl : xs.length ≤ 5) :
    ∃ a b y z : Int, a<b ∧ y<z ∧ (b=a+1 ∨ z=y+1) ∧
      ∀ p : Point, R.Changed p ↔ (p.1=a ∨ p.1=b) ∧ (p.2=y ∨ p.2=z) := by
  obtain ⟨a,b,y,z,hx,hy,he⟩ := R.corners hc hl
  refine ⟨a,b,y,z,hx,hy,?_,he⟩
  apply Classical.byContradiction
  intro hn
  have h₀ : R.Changed (a,y) := (he _).mpr ⟨Or.inl rfl,Or.inl rfl⟩
  have hl (p : Point) (h : R.Changed p) : y ≤ p.2 := by have := (he p).mp h;omega
  have hw (p : Point) (h : R.Changed p) (_ : p.2 ≤ y+1) : a ≤ p.1 ∧ p.1 ≤ b := by
    have := (he p).mp h
    omega
  rcases R.exposed (by omega : a+2≤b) h₀ hl hw with ⟨i,hi,hj,hp⟩|⟨i,hi,hj,hp⟩
  · have hh : i=a ∨ i=b := ((he _).mp hp).1
    omega
  · have hh : y+1=y ∨ y+1=z := ((he _).mp hp).2
    omega

end LangtonsAnt.Ridge.Return
