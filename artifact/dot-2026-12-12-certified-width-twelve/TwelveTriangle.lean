import TwelveTriangleData
import SubbandMask
import DiagonalRimMask

/-! Every actual aligned history preserves the western-triangle invariant. -/
namespace LangtonsAnt.Twelve

def localPt (X B : Int) (p : Point) : Point := (p.1-X,p.2+X-B)

theorem local_weight (X B : Int) (p : Point) : weight (localPt X B p) = weight p-B := by
  simp [localPt,weight]; omega

theorem local_move (X B : Int) (p : Point) (d : Direction) :
    localPt X B (move p d) = move (localPt X B p) d := by
  cases d <;> simp [localPt,move] <;> omega

def Triangle (X B : Int) (b : Board) (m : Nat) : Prop :=
  ∀ p, inside (localPt X B p) = true → b p = m.testBit (index (localPt X B p))

private theorem triangle_flip {X B : Int} {b : Board} {m : Nat} {p : Point}
    (ht : Triangle X B b m) (hi : inside (localPt X B p) = true) :
    Triangle X B (flip b p) (m ^^^ 2^(index (localPt X B p))) := by
  intro q hq
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ht q hq]
  by_cases he : q=p
  · subst q; simp
  · have hn : index (localPt X B p) ≠ index (localPt X B q) := by
      intro h
      have h' := index_unique hi hq h
      simp only [localPt,Prod.mk.injEq] at h'
      exact he (Prod.ext (by omega) (by omega))
    simp [flip_other _ he,hn]

private theorem triangle_outside {X B : Int} {b : Board} {m : Nat} {p : Point}
    (ht : Triangle X B b m) (hi : inside (localPt X B p) = false) :
    Triangle X B (flip b p) m := by
  intro q hq
  have hn : q ≠ p := by intro h; subst q; rw [hq] at hi; contradiction
  rw [flip_other _ hn,ht q hq]

private theorem flip_bound {m i : Nat} (hm : m < 1024) (hi : i<10) :
    m ^^^ 2^i < 1024 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨j,hj,hj'⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow
    (show 2^10 ≤ m ^^^ 2^i by omega)
  have h : m < 2^j :=
    Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  simp [Nat.testBit_xor,Nat.testBit_lt_two_pow h,show i≠j by omega] at hj'

def Admissible (X B : Int) (s : State) : Prop :=
  ∃ m, m < 1024 ∧ Triangle X B s.board m ∧
    (permits (localPt X B s.pos) s.dir).testBit m = true

theorem admissible_step {X B : Int} {s : State} (ha : (B+1)%2 = axisParity s)
    (h₀ : B ≤ weight s.pos) (h₁ : B ≤ weight (step s).pos)
    (h : Admissible X B s) : Admissible X B (step s) := by
  obtain ⟨m,hm,ht,hl⟩ := h
  have hm' : localPt X B (step s).pos = move (localPt X B s.pos) (step s).dir :=
    local_move X B s.pos _
  cases hi : inside (localPt X B s.pos) with
  | false =>
    refine ⟨m,hm,triangle_outside ht hi,?_⟩
    rw [hm']
    refine enter_permits hi (by rw [local_weight];omega) ?_ (outer_permits hi hl)
    rw [←hm',local_weight]
    rw [←axisParity_step s] at ha
    unfold axisParity at ha
    omega
  | true =>
    refine ⟨_,flip_bound hm (index_bound hi),triangle_flip ht hi,?_⟩
    have hd : (step s).dir = turn (m.testBit (index (localPt X B s.pos))) s.dir := by
      change turn (s.board s.pos) s.dir = _
      rw [ht _ hi]
    rw [hm',hd]
    apply permits_next hi hm hl
    rw [←hd,←hm',local_weight]
    omega

theorem admissible_run {X B : Int} {s : State} {n : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2 = axisParity s) (hs : ∀ i, i ≤ n → B ≤ weight (run s i).pos) :
    Admissible X B (run s n) := by
  induction n with
  | zero =>
    rw [run_zero]
    refine ⟨0,by decide,?_,?_⟩
    · intro p hp
      have ht := of_decide_eq_true hp
      simp only [localPt,weight] at ht
      rw [hw _ (by omega)]
      simp
    · have ho : inside (localPt X B s.pos) = false := by
        apply decide_eq_false
        simp only [localPt,weight]
        omega
      have he : (localPt X B s.pos).1 ≠ 0 := by simp [localPt];omega
      have h₂ : localPt X B s.pos ≠ (0,2) := by intro h; exact he (congrArg Prod.fst h)
      have h₄ : localPt X B s.pos ≠ (0,4) := by intro h; exact he (congrArg Prod.fst h)
      simp only [permits,ho,h₂,h₄,Bool.false_eq_true,false_and,↓reduceIte]
      decide +kernel
  | succ n ih =>
    exact admissible_step (ha.trans (axisParity_run s n).symm)
      (hs n (by omega)) (hs (n+1) (by omega)) (ih (fun i hi => hs i (by omega)))

open RimMask BoardTrace

private theorem line_arrival {s : State} {n : Nat} {Y B : Int}
    (hb : ∀ i : Nat, i ≤ 12 → s.board (line true Y B i) = false)
    (hp : ∀ i, i < n → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (hc : 2*Y < (middle s).2) (he : (run s n).dir = .east)
    (ha : weight (run s n).pos % 2 = B%2) :
    alt 13 (fun i => (run s n).board (line true Y B i)) % 4 =
      if (run s n).pos.2 < Y then 2 else if (run s n).pos.2 = Y then 1 else 0 := by
  have h := stripe_local_run true Y s n (line_nodup true Y B 13)
    (fun i hi hx => line_mem (W:=12) hx (by have := hp i hi; omega))
  rw [stripe_line (fun i hi => hb i (by omega))] at h
  have h₀ := ray_fold true Y s
  change fold4 (ray true Y s) = clip (middle s).2 Y at h₀
  unfold fold4 clip remainder at h₀
  have hr : ray true Y (run s n) =
      -(if B%2=0 then 1 else -1) *
        (stair Y (run s n).pos.2 + 2 * delta Y (run s n).pos.2) := by
    have hs : checkerSign (run s n).pos = (if B%2=0 then 1 else -1) := by
      unfold checkerSign
      unfold weight at ha
      simp [ha]
    simp only [ray,headPotY,headPot,he,rotateDir,Direction.right,
      checkerSign_rotatePoint_east,hs,↓reduceIte]
    rfl
  rw [hr] at h
  unfold delta stair at h
  split at h <;> (repeat' first | omega | split at h | split)

private theorem alt_split {n j : Nat} {f r a : Nat → Bool} (hj : j ≤ n)
    (hr : ∀ i, i < j → f i = r i)
    (ha : ∀ i, j ≤ i → i < n → f i = a i) :
    alt n f = alt j r + alt n (fun i => if j ≤ i then a i else false) := by
  have suc (n : Nat) (g : Nat → Bool) : alt (n+1) g = alt n g + charge n (g n) := by
    simp [alt,List.range_succ]
  have aux (k : Nat) (hk : j ≤ k) (hu : k ≤ n) :
      alt k f = alt j r + alt k (fun i => if j ≤ i then a i else false) := by
    suffices hbase : alt j f = alt j r + alt j (fun i => if j ≤ i then a i else false) by
      induction k with
      | zero => simp [show j=0 by omega,alt]
      | succ k ih =>
        by_cases he : j=k+1
        · rw [←he]; exact hbase
        have hj' : j ≤ k := by omega
        rw [suc,suc k (fun i => if j ≤ i then a i else false),ih hj' (by omega),ha k hj' (by omega)]
        simp [hj',Int.add_assoc]
    ·
      have e₁ : alt j f = alt j r := by
        unfold alt
        apply congrArg List.sum
        apply List.map_congr_left
        intro i hi
        rw [hr i (List.mem_range.mp hi)]
      have e₂ : alt j (fun i => if j ≤ i then a i else false) = 0 := by
        suffices h : ∀ l ≤ j, alt l (fun i => if j ≤ i then a i else false) = 0 from
          h _ (by omega)
        intro l hl
        induction l with
        | zero => rfl
        | succ l ih =>
          rw [suc,ih (by omega)]
          simp [show ¬j≤l by omega,charge]
      rw [e₁,e₂,Int.add_zero]
  exact aux n hj (Nat.le_refl _)

def rear (m j : Nat) : Int := alt j (fun h => m.testBit (index ((h:Int)-j,j)))
def eastSum (b j : Nat) : Int :=
  alt 13 (fun h => if j ≤ h then b.testBit (13*(h-j)+h) else false)
def target (e j : Nat) : Int := if e<j then 2 else if e=j then 1 else 0

theorem eastSum_mod {X B : Int} {s : State} {t b m e j : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2 = axisParity s) (hs : ∀ i, i ≤ t →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (he : (run s t).dir = .east) (hp : (run s t).pos.1 = X)
    (hh : weight (run s t).pos = B+e)
    (hm : Subband.Mask 13 X B (run s t).board b)
    (ht : Triangle X B (run s t).board m) (hj : j ≤ 4) :
    eastSum b j % 4 = (target e j - rear m j) % 4 := by
  let Y := B-X+j
  have hc : 2*Y < (middle s).2 := by
    have h := (hs 0 (by omega)).1
    rw [run_zero] at h
    unfold weight at h
    dsimp [Y]
    cases hd : s.dir <;> simp [middle,move,hd] <;> omega
  have hpar : weight (run s t).pos % 2 = B%2 := by
    rw [←axisParity_run s t] at ha
    unfold axisParity at ha
    simp only [he,Direction.horizontal,↓reduceIte] at ha
    omega
  have w (i : Nat) : weight (line true Y B i) = B+i := by simp [line,weight] <;> omega
  have h := line_arrival (Y:=Y) (B:=B)
    (fun i _ => hw _ (by simp [line,Y];omega)) (fun i hi => hs i (by omega)) hc he hpar
  have hsplit : alt 13 (fun i => (run s t).board (line true Y B i)) =
      rear m j + eastSum b j := by
    unfold rear eastSum
    refine alt_split (by omega) ?_ ?_
    · intro i hi
      have hloc : localPt X B (line true Y B i) = ((i:Int)-j,(j:Int)) := by
        simp [localPt,line,Y];omega
      rw [ht _ (by
        rw [hloc]
        apply decide_eq_true
        simp only [weight]
        omega),hloc]
    · intro i hi hu
      have he' : (line true Y B i).1-X = (i-j:Nat) := by simp [line,Y];omega
      rw [hm _ (by omega) (by rw [w];omega) (by rw [w];omega),w,he']
      simp [show B+(i:Int)-B=i by omega]
  rw [hsplit] at h
  unfold target
  unfold weight at hh
  dsimp [Y] at h
  split at h <;> (repeat' first | omega | split at h | split)

#print axioms admissible_run
#print axioms eastSum_mod
end LangtonsAnt.Twelve
