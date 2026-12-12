import TightFreshFront
import FreshPeriod

/-!
# Checked early-excursion transitions on a fresh east half-plane

Before crossing the line again, the unrestricted gap to its west does
not affect the east board. Here the board is **not truncated in x**:
a bit at index 11*x+h stores the colour at relative column x ≥ 0
and relative height 0 ≤ h ≤ 10. Everything off the strip is white.
The finite checker is conservative: running out of fuel is a failed
certificate, never a proof of non-escape.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh.Prefix
open WhiteBarrier WhiteBarrier.RecordCorner EastExcursionReplay

variable {s : State} {X B L : Int}

def cell (x h : Int) : Nat := 11*x.toNat+h.toNat

def bit (b : Nat) (x h : Int) : Bool :=
  if 0 ≤ h ∧ h ≤ 10 then b.testBit (cell x h) else false

def Matches (s : State) (X B : Int) (b : Nat) : Prop :=
  ∀ p, X ≤ p.1 → s.board p = bit b (p.1-X) (weight p-B)

def confined (s : State) (B : Int) : Prop :=
  ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+10

def recordFloor (s : State) (X B : Int) : Prop :=
  ∀ Y, X ≤ Y → ∀ t, First s false Y t → 6 ≤ weight (run s t).pos - B

/-- A ceiling on the relative x-coordinates seen *strictly before* t. -/
def Seen (s : State) (X high : Int) (t : Nat) : Prop :=
  ∀ j, j<t → (run s j).pos.1-X ≤ high

private theorem update {b : Nat} (ha : Matches s X B b)
    (hx : X ≤ s.pos.1) (hh : B ≤ weight s.pos ∧ weight s.pos ≤ B+10) :
    Matches (step s) X B (b ^^^ 2 ^ cell (s.pos.1-X) (weight s.pos-B)) := by
  intro p hp
  change flip s.board s.pos p = _
  by_cases he : p = s.pos
  · subst p
    rw [flip_same,ha _ hp]
    simp only [bit,ite_eq_left (show 0 ≤ weight s.pos-B ∧ weight s.pos-B ≤ 10 by omega),
      Nat.testBit_xor,Nat.testBit_two_pow]
    simp
  · rw [flip_other _ he,ha _ hp]
    unfold bit
    split
    · rename_i hy
      have hn : cell (s.pos.1-X) (weight s.pos-B) ≠ cell (p.1-X) (weight p-B) := by
        intro h
        apply he
        unfold cell weight at h
        unfold weight at hh hy
        apply Prod.ext <;> omega
      simp [Nat.testBit_xor,hn]
    · rfl

/-- Test one excursion. The accepting predicate sees the post-exit board
and the new bound on the easternmost coordinate. -/
def scan (accept : Nat → Int → Bool) :
    Nat → Nat → Int → Int → Int → Direction → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, b, high, x, h, d =>
    if h < 0 ∨ 10 < h then true
    else if x < 0 then accept b high
    else if high < x ∧ h < 6 then true
    else
      let z := cell x h
      let e := turn (b.testBit z) d
      scan accept fuel (b ^^^ 2^z) (max high x) (x+dx e) (h+dy e) e

theorem scan_sound {accept : Nat → Int → Bool} {f b t : Nat} {high : Int}
    (hs : confined s B) (hr : recordFloor s X B)
    (ha : Matches (run s t) X B b) (hseen : Seen s X high t)
    (hok : scan accept f b high ((run s t).pos.1-X)
      (weight (run s t).pos-B) (run s t).dir = true) :
    ∃ u, t ≤ u ∧ (run s u).pos.1 < X ∧ ∃ c k,
      Matches (run s u) X B c ∧ Seen s X k u ∧ accept c k = true := by
  induction f generalizing t b high with
  | zero => contradiction
  | succ f ih =>
    have hy := hs t
    rw [scan,ite_eq_right (by omega)] at hok
    by_cases hx : (run s t).pos.1-X < 0
    · rw [ite_eq_left hx] at hok
      exact ⟨t,Nat.le_refl _,by omega,b,high,ha,hseen,hok⟩
    have hvalid : ¬(high < (run s t).pos.1-X ∧ weight (run s t).pos-B < 6) := by
      intro hbad
      have hfirst : First s false (run s t).pos.1 t := by
        refine ⟨rfl,?_⟩
        intro j hj
        change (run s j).pos.1 < (run s t).pos.1
        have := hseen j hj
        omega
      have := hr _ (by omega) t hfirst
      omega
    rw [ite_eq_right hx,ite_eq_right hvalid] at hok
    have hseen' : Seen s X (max high ((run s t).pos.1-X)) (t+1) := by
      intro j hj
      by_cases he : j=t
      · subst j; exact Int.le_max_right _ _
      · exact Int.le_trans (hseen j (by omega)) (Int.le_max_left _ _)
    have hx' : X ≤ (run s t).pos.1 := by omega
    have hs' := update ha hx' hy
    have hrun : run s (t+1) = step (run s t) := rfl
    rw [← hrun] at hs'
    have hdis := ha (run s t).pos hx'
    rw [bit,ite_eq_left (by omega)] at hdis
    have hok' : scan accept f
        (b ^^^ 2 ^ cell ((run s t).pos.1-X) (weight (run s t).pos-B))
        (max high ((run s t).pos.1-X)) ((run s (t+1)).pos.1-X)
        (weight (run s (t+1)).pos-B) (run s (t+1)).dir = true := by
      simp only [hrun,step,move_x,move_y,hdis]
      rw [show ∀ a b c : Int, a+b-c = a-c+b by intros; omega]
      rw [show ∀ a b c : Int, a+b-c = a-c+b by intros; omega]
      exact hok
    obtain ⟨u,hu,hu'⟩ := ih hs' hseen' hok'
    exact ⟨u,by omega,hu'⟩

#print axioms scan_sound

structure Row where
  bits : Nat
  high : Int
  q1 : Nat
  q3 : Nat
  q5 : Nat
  q7 : Nat
  q9 : Nat
  deriving DecidableEq

def capacity (r : Row) : Nat → Nat
  | 1 => r.q1
  | 3 => r.q3
  | 5 => r.q5
  | 7 => r.q7
  | 9 => r.q9
  | _ => 0

def letters := slots 10 1

def initial : Row := ⟨0,-1,3,10,15,6,1⟩

def after (r : Row) (j b : Nat) (high : Int) : Row :=
  let q := spend (capacity r) j
  ⟨b,high,q 1,q 3,q 5,q 7,q 9⟩

theorem after_capacity (r : Row) (j b : Nat) (high : Int) {i : Nat}
    (hi : i ∈ letters) :
    capacity (after r j b high) i = spend (capacity r) j i := by
  rw [show letters = [1,3,5,7,9] by decide +kernel] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

def passes (accept : Row → Bool) (r : Row) : Bool :=
  letters.all fun j =>
    capacity r j == 0 || scan (fun b k => accept (after r j b k)) 129 r.bits r.high 0 (j+1) .east

structure Region (s : State) (X B L : Int) : Prop where
  strip : confined s B
  start : s.pos.1 < L
  clean : ∀ p : Point, L ≤ p.1 → s.board p = false
  far : L+11 ≤ X
  parity : phase s B = 1
  records : recordFloor s X B
  escape : EscapesEast s

def Ready (s : State) (X B : Int) (r : Row) : Prop :=
  -1 ≤ r.high ∧ ∃ t, ∃ es : List Nat, (run s t).pos.1 < X ∧ Matches (run s t) X B r.bits ∧ Seen s X r.high t ∧
    es.Nodup ∧ (∀ e ∈ es, e < t ∧ Crossing X s e) ∧
    ∀ j ∈ letters, (es.map (height s)).count (mark B j) + capacity r j = quota 10 j

theorem initial_ready (a : Region s X B L) : Ready s X B initial := by
  have := a.start
  have := a.far
  refine ⟨by decide,0,([]:List Nat),?_,?_,?_,by simp,by simp,?_⟩
  · rw [run_zero]; omega
  · intro p hp
    rw [run_zero,a.clean p (by omega)]
    simp [bit,initial]
  · intro j hj; omega
  · simp only [List.map_nil,List.count_nil,Nat.zero_add]
    intro j hj
    rw [show letters = [1,3,5,7,9] by decide +kernel] at hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem next_entry (a : Region s X B L) {t b : Nat} {high : Int}
    (ht : (run s t).pos.1 < X) (ha : Matches (run s t) X B b) (hv : Seen s X high t)
    (hh : -1 ≤ high) :
    ∃ e, t ≤ e ∧ Crossing X s e ∧ Matches (run s (e+1)) X B b ∧ Seen s X high (e+1) := by
  let u := run s t
  obtain ⟨N,hN⟩ := a.escape X
  have htop : East X (run u N) := by
    dsimp only [u]
    rw [← run_add]
    exact Int.le_of_lt (hN _ (by omega))
  obtain ⟨k,_,hk,hl⟩ := least_witness (fun k => East X (run u k)) N htop
  have hkp : k ≠ 0 := by
    intro h0
    rw [h0,run_zero] at hk
    change X ≤ (run s t).pos.1 at hk
    omega
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  have hgap := west_gap_preserves u (i+1) hl
  have hre (j : Nat) : run u j = run s (t+j) := (run_add s t j).symm
  rw [hre,←Nat.add_assoc] at hk
  refine ⟨t+i, by omega,⟨?_,hk⟩,?_,?_⟩
  · rw [← hre i]
    exact hl _ (by omega)
  · intro p hp
    rw [hre,←Nat.add_assoc] at hgap
    rw [← hgap p hp]
    exact ha _ hp
  · intro j hj
    by_cases h0 : j<t
    · exact hv j h0
    · have h := hl (j-t) (by omega)
      rw [hre,show t+(j-t)=j by omega] at h
      unfold East at h
      omega

/-- One successful transfer spends the entry symbol once; for the next
round it suffices to remember only the board, the record ceiling and
the five remaining quotas. The list of crossing times is a proof witness
and is not part of the finite code. -/
theorem advance (a : Region s X B L) {r : Row} (hr : Ready s X B r)
    {accept : Row → Bool} (hok : passes accept r = true) :
    ∃ r', Ready s X B r' ∧ accept r' = true := by
  obtain ⟨hh,t,es,ht,ha,hv,hn,hes,hcount⟩ := hr
  obtain ⟨e,he,hc,ha',hv'⟩ := next_entry a ht ha hv hh
  have hel : e ∉ es := fun hm => by have := hes _ hm; omega
  have hn' : (e::es).Nodup := List.nodup_cons.mpr ⟨hel,hn⟩
  have hes' : ∀ u ∈ e::es, u < e+1 ∧ Crossing X s u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨by omega,hc⟩
    · have := hes _ hu
      exact ⟨by omega,this.2⟩
  obtain ⟨j,hj,hmark⟩ := mem_slot (W:=10) a.strip hc
  have hlim := symbol_quota (W:=10) a.strip a.start a.clean (by have := a.far; omega) hn' hes' hj
  rw [a.parity] at hj
  have hjp : capacity r j ≠ 0 := by
    have := hcount j hj
    rw [List.map_cons,hmark,List.count_cons_self] at hlim
    omega
  have hscan := List.all_eq_true.mp hok j hj
  simp only [beq_iff_eq,Bool.or_eq_true,hjp,false_or] at hscan
  have hx := (crossing_facts (B:=B) hc).2.1
  have hy : weight (run s (e+1)).pos-B = (j:Int)+1 := by
    unfold height mark at hmark
    omega
  have hd := (crossing_pose hc).2
  have hreal : scan (fun b k => accept (after r j b k)) 129 r.bits r.high
      ((run s (e+1)).pos.1-X) (weight (run s (e+1)).pos-B) (run s (e+1)).dir = true := by
    rw [hx,Int.sub_self,hy,hd]
    exact hscan
  obtain ⟨u,hu,hu',b,k,hb,hk,hacc⟩ := scan_sound a.strip a.records ha' hv' hreal
  have hpos : -1 ≤ k := by
    have hlt : e+1 < u := by
      by_cases h0 : e+1=u
      · rw [h0] at hx; omega
      · omega
    have := hk (e+1) hlt
    omega
  refine ⟨after r j b k, ⟨hpos,u,e::es,hu',hb,hk,hn',?_,?_⟩,hacc⟩
  · intro i hi
    have := hes' i hi
    exact ⟨by omega,this.2⟩
  · intro i hi
    have hh := hcount i hi
    rw [List.map_cons,hmark,after_capacity r j b k hi]
    by_cases heq : i=j
    · subst i
      rw [List.count_cons_self]
      simp only [spend,↓reduceIte]; omega
    · rw [List.count_cons_of_ne (show mark B j ≠ mark B i by unfold mark; omega)]
      simpa only [spend,heq,↓reduceIte] using hh

#print axioms advance

/-- Search trees are merely positive membership certificates. A malformed
ordering cannot admit a row which is not a leaf. -/
inductive Table where
  | leaf (xs : List Row)
  | fork (pivot : Nat) (l r : Table)

def Table.rows : Table → List Row
  | .leaf xs => xs
  | .fork _ l r => l.rows ++ r.rows

def Table.has : Table → Row → Bool
  | .leaf xs, x => xs.any fun y => decide (x = y)
  | .fork p l r, x => if x.bits < p then l.has x else r.has x

def Table.all : Table → (Row → Bool) → Bool
  | .leaf xs, f => xs.all f
  | .fork _ l r, f => l.all f && r.all f

theorem Table.all_fork (p : Nat) {l r : Table} {f : Row → Bool} (hl : l.all f = true)
    (hr : r.all f = true) : (Table.fork p l r).all f = true := by
  rw [all,hl,hr]; rfl

theorem Table.mem {x : Row} {T : Table} (hx : T.has x = true) : x ∈ T.rows := by
  induction T with
  | leaf xs =>
    obtain ⟨y,hy,he⟩ := List.any_eq_true.mp hx
    rw [of_decide_eq_true he]
    exact hy
  | fork p l r ihl ihr =>
    rw [rows,List.mem_append]
    rw [has] at hx
    split at hx
    · exact .inl (ihl hx)
    · exact .inr (ihr hx)

theorem Table.of_all {x : Row} {T : Table} {f : Row → Bool}
    (hok : T.all f = true) (hx : T.has x = true) : f x = true := by
  induction T with
  | leaf xs => exact List.all_eq_true.mp hok _ (mem hx)
  | fork p l r ihl ihr =>
    rw [all,Bool.and_eq_true] at hok
    rw [has] at hx
    split at hx
    · exact ihl hok.1 hx
    · exact ihr hok.2 hx

def reachable (s : State) (X B : Int) (T : Table) : Prop :=
  ∃ r, Ready s X B r ∧ T.has r = true

theorem next_table (a : Region s X B L) {T U : Table}
    (hT : reachable s X B T) (hok : T.all (passes U.has) = true) :
    reachable s X B U := by
  obtain ⟨r,hr,hx⟩ := hT
  exact advance a hr (Table.of_all hok hx)

def cost (T : Table) := (T.rows.map fun r => permutations letters (capacity r)).sum

theorem cost_fork (p : Nat) (l r : Table) :
    cost (Table.fork p l r) = cost l + cost r := by
  simp [cost,Table.rows]

end LangtonsAnt.DiagonalStrip.Fresh.Prefix
