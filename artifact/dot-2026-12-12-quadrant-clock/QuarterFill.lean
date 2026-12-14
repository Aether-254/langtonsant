import QuarterTick
import QuarterGrid
import QuarterTurns

namespace LangtonsAnt.ReadClock.Quadrant
open BoardTrace AxialCurrent DiagonalStrip

/-!
# Empty near rays and an odd northeast change

If both endpoint heads are outside a quadrant, the only changes
inside it are strictly northeast of its corner, and their number is
odd, then at that corner **all four** port counts are 2 modulo 4.
The local time is positive despite vanishing modulo 4.
-/

def Exact (p : Point) (s t : State) (xs : List Point) : Prop :=
  ∀ q, q ∈ xs ↔ NE p q ∧ s.board q ≠ t.board q

theorem cost_two {b : Bool} {p q : Point} {s : State}
    (hp : NE p q) (hh : coord (!b) p < coord (!b) q) : weightAt b p s q = 2 := by
  simp [weightAt,rayCost,hp,Int.ne_of_gt hh]

theorem paid {b : Bool} {p : Point} {s t : State} {xs : List Point}
    (h : ∀ q ∈ xs, s.board q ≠ t.board q ∧ weightAt b p s q = 2) :
    (bill (weightAt b p s) s.board t.board xs - 2 * (xs.length : Int)) % 4 = 0 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨hc,hw⟩ := h q (by simp)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [bill_cons,hw,List.length_cons,Int.natCast_add]
    have hf : change s.board t.board q = 1 ∨ change s.board t.board q = -1 := by
      cases ha : s.board q <;> cases hb : t.board q <;> simp [ha,hb,change] at hc ⊢
    rcases hf with hf|hf <;> rw [hf] <;> omega

theorem near_two (b : Bool) {p : Point} {s : State} {n : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, coord (!b) p < coord (!b) q)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    port s p (side b) n % 4 = 2 := by
  have hc : Records (weightAt b p s) s.board (run s n).board xs := by
    intro q hw hq
    apply (he q).mpr
    refine ⟨?_,hq⟩
    exact Classical.byContradiction (fun h => hw (by simp [weightAt,rayCost,h]))
  have hb := paid (b := b) (p := p) (s := s) (t := run s n) (xs := xs)
    (fun q hq => ⟨((he q).mp hq).2,cost_two ((he q).mp hq).1 (hr q hq)⟩)
  have h := port_rule b p s n hd hc
  simp [correction,offset,hs,ht] at h
  omega

abbrev Beyond (p q : Point) : Prop := p.1 < q.1 ∧ p.2 < q.2

theorem far_two (b : Bool) {p : Point} {s : State} {n : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, Beyond p q)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    port s p (opp (side b)) n % 4 = 2 := by
  let d := opp (side b)
  let r := move p d
  have hug (q : Point) : NE r q → NE p q := by
    cases b <;> simp [r,d,opp,side,move,NE] <;> omega
  have hq (q : Point) (h : q ∈ xs) : NE r q ∧ coord (!b) r < coord (!b) q := by
    have hh := hr q h
    cases b <;> simp [r,d,opp,side,move,NE,coord,Beyond] at hh ⊢ <;> omega
  have hex : Exact r s (run s n) xs := by
    intro q
    exact ⟨fun h => ⟨(hq q h).1,((he q).mp h).2⟩,
      fun h => (he q).mpr ⟨hug q h.1,h.2⟩⟩
  have hn := near_two b hd ho hex (fun q h => (hq q h).2)
    (fun h => hs (hug _ h)) (fun h => ht (hug _ h))
  have no {t : State} (h : ¬ NE p t.pos) :
      incoming p d t = 0 ∧ incoming r (opp d) t = 0 := by
    have hp : t.pos ≠ p := fun hp => h (by rw [hp];simp [NE])
    have hk : t.pos ≠ r := fun hk => h (hug _ (by rw [hk];simp [NE]))
    simp [incoming,hp,hk]
  have h := port_balance s p d n
  rw [(no hs).1,(no hs).2,(no ht).1,(no ht).2] at h
  have hh : opp d = side b := by cases b <;> rfl
  change port s p d n % 4 = 2
  change port s p d n + 0 + 0 = port s r (opp d) n + 0 + 0 at h
  rw [hh] at h
  omega

theorem odd_quadrant {p : Point} {s : State} {n : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, Beyond p q)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    (∀ d, port s p d n % 4 = 2) ∧
    4 ≤ (visitTimes s p n).length ∧ (visitTimes s p n).length%4 = 0 := by
  have hh (d : Direction) : port s p d n % 4 = 2 := by
    cases d with
    | north => exact far_two true hd ho he hr hs ht
    | east => exact far_two false hd ho he hr hs ht
    | south => exact near_two true hd ho he (fun q h => (hr q h).1) hs ht
    | west => exact near_two false hd ho he (fun q h => (hr q h).2) hs ht
  exact ⟨hh,by have := hh .west;have := hh .east;have := (port_axes s p n).1;omega⟩


/-!
# A fourfold area charge for odd isolated quadrants

Suppose neither endpoint head belongs to the closed northeast
quadrant based at p. If the changes in it are odd in number and
start only after w clear columns and h clear rows, then the w by h
rectangle at p was restored, but had at least four visits per site.
The full endpoint Hamming distance can be charged in addition.
-/

theorem blank_block {p : Point} {s : State} {n w h : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos)
    {r : Point} (hm : r ∈ block p w h) :
    (∀ d, port s r d n % 4 = 2) ∧
    4 ≤ (visitTimes s r n).length ∧ (visitTimes s r n).length%4 = 0 ∧
    s.board r = (run s n).board r := by
  have hh := block_spec hm
  have hle (q : Point) : NE r q → NE p q := by unfold NE;omega
  have hfar (q : Point) (hq : q ∈ xs) : Beyond r q := by
    have := hr q hq
    unfold Beyond
    omega
  have hey : Exact r s (run s n) xs := by
    intro q
    constructor
    · intro hq
      have hh := hfar q hq
      exact ⟨⟨Int.le_of_lt hh.1,Int.le_of_lt hh.2⟩,((he q).mp hq).2⟩
    · exact fun hq => (he q).mpr ⟨hle q hq.1,hq.2⟩
  obtain ⟨ha,hb,hc⟩ := odd_quadrant hd ho hey hfar
    (fun h => hs (hle _ h)) (fun h => ht (hle _ h))
  refine ⟨ha,hb,hc,?_⟩
  exact Classical.byContradiction (fun h => (Int.lt_irrefl _)
    (hfar r ((hey r).mpr ⟨by simp [NE],h⟩)).1)

/-- ys may be any list of distinct changed cells, anywhere. -/
theorem area {p : Point} {s : State} {n w h : Nat} {xs ys : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos)
    (hy : ys.Nodup) (hc : ∀ q ∈ ys, s.board q ≠ (run s n).board q) :
    4*(w*h) + ys.length ≤ n := by
  obtain ⟨hu,hk⟩ := block_size p w h
  rw [← hk]
  apply charge_both _ hu hy hc
  intro q hq
  obtain ⟨_,hh,_,hr⟩ := blank_block hd ho he hr hs ht hq
  exact ⟨hh,hr⟩

/-!
# The two additional exterior strips

Every turn counted at a corner port has a matching turn at
its neighbour unless it meets the initial or terminal entry.
The two outer neighbours remain in the quadrant, so every point
of the top and right strips has at least two visits.
-/

def rim (p : Point) (w h : Nat) : List Point :=
  block (p.1+w,p.2) 1 h ++ block (p.1,p.2+h) w 1

theorem rim_spec {p q : Point} {w h : Nat} (hq : q ∈ rim p w h) :
    (q.1 = p.1+w ∧ p.2 ≤ q.2 ∧ q.2 < p.2+h) ∨
    (q.2 = p.2+h ∧ p.1 ≤ q.1 ∧ q.1 < p.1+w) := by
  rcases List.mem_append.mp hq with ht|ht
  · have := block_spec ht
    left;omega
  · have := block_spec ht
    right;omega

theorem rim_size (p : Point) (w h : Nat) :
    (rim p w h).Nodup ∧ (rim p w h).length = w+h := by
  obtain ⟨ha,hb⟩ := block_size (p.1+w,p.2) 1 h
  obtain ⟨hc,hd⟩ := block_size (p.1,p.2+h) w 1
  constructor
  · apply List.nodup_append.mpr
    refine ⟨ha,hc,?_⟩
    intro a h₁ b h₂ he
    subst b
    have := block_spec h₁
    have := block_spec h₂
    omega
  · simp [rim,hb,hd,Nat.add_comm]

theorem rim_paid {p : Point} {s : State} {n w h : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos)
    {r : Point} (hm : r ∈ rim p w h) :
    2 ≤ (visitTimes s r n).length ∧ s.board r = (run s n).board r := by
  have hh := rim_spec hm
  have hle (q : Point) : NE r q → NE p q := by unfold NE;omega
  have hey : Exact r s (run s n) xs := by
    intro q
    constructor
    · intro hq
      have hh' := hr q hq
      exact ⟨by unfold NE;omega,((he q).mp hq).2⟩
    · exact fun hq => (he q).mpr ⟨hle q hq.1,hq.2⟩
  have hs' : ¬ NE r s.pos := fun h => hs (hle _ h)
  have ht' : ¬ NE r (run s n).pos := fun h => ht (hle _ h)
  constructor
  · have ha := port_axes s r n
    rcases hh with hh|hh
    · have hz : port s r .west n % 4 = 2 :=
        near_two false hd ho hey (fun q hq => show r.2 < q.2 from
          Int.lt_of_lt_of_le hh.2.2 (hr q hq).2) hs' ht'
      omega
    · have hz : port s r .south n % 4 = 2 :=
        near_two true hd ho hey (fun q hq => show r.1 < q.1 from
          Int.lt_of_lt_of_le hh.2.2 (hr q hq).1) hs' ht'
      omega
  · apply Classical.byContradiction
    intro h
    have := hr r ((hey r).mpr ⟨by simp [NE],h⟩)
    omega

theorem region_charge {p : Point} {s : State} {n w h : Nat} {xs ys : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos)
    (hy : ys.Nodup) (hc : ∀ q ∈ ys, s.board q ≠ (run s n).board q) :
    let ps := block p w h ++ rim p w h ++ ys
    ps.Nodup ∧ 4*(w*h) + 2*(w+h) + ys.length ≤
      (ps.map fun q => (visitTimes s q n).length).sum := by
  obtain ⟨hb,hbk⟩ := block_size p w h
  obtain ⟨hf,hfk⟩ := rim_size p w h
  have hbf : (block p w h ++ rim p w h).Nodup := List.nodup_append.mpr ⟨hb,hf,by
    intro q hq r hr he
    subst r
    have := block_spec hq
    have := rim_spec hr
    omega⟩
  have hbd : (block p w h ++ rim p w h ++ ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hbf,hy,?_⟩
    intro q hq r h₁ he'
    subst r
    apply hc q h₁
    rcases List.mem_append.mp hq with hq|hq
    · exact (blank_block hd ho he hr hs ht hq).2.2.2
    · exact (rim_paid hd ho he hr hs ht hq).2
  have hbb := charge_list (s := s) (n := n) (ps := block p w h) (k := 4)
    (fun q hq => (blank_block hd ho he hr hs ht hq).2.1)
  have hff := charge_list (s := s) (n := n) (ps := rim p w h) (k := 2)
    (fun q hq => (rim_paid hd ho he hr hs ht hq).1)
  have hyy := charge_list (s := s) (n := n) (ps := ys) (k := 1)
    (fun q hq => changed_visit s q n (hc q hq))
  refine ⟨hbd,?_⟩
  rw [List.map_append,List.map_append,List.sum_append,List.sum_append]
  rw [hbk] at hbb
  rw [hfk] at hff
  omega

theorem full_area {p : Point} {s : State} {n w h : Nat} {xs ys : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos)
    (hy : ys.Nodup) (hc : ∀ q ∈ ys, s.board q ≠ (run s n).board q) :
    4*(w*h) + 2*(w+h) + ys.length ≤ n := by
  obtain ⟨hnd,hreg⟩ := region_charge hd ho he hr hs ht hy hc
  exact Nat.le_trans hreg (probe_bound s n hnd)

theorem odd_area {p : Point} {s : State} {n w h : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    (2*w+1)*(2*h+1) ≤ n := by
  have h := full_area hd ho he hr hs ht hd (fun q hq => ((he q).mp hq).2)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,
    Nat.mul_assoc 2 w (2*_),
    Nat.mul_left_comm w 2]
  omega


/-!
# Local occupation witness and fresh quadrants

All of the extra occupation is in the restored corner and the two
strips themselves. At an interior site the first possible count,
four, requires all four pairs of adjacent ports exactly once.
-/

theorem four_or_eight {p : Point} {s : State} {n : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, Beyond p q) (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    ((visitTimes s p n).length = 4 ∧ ∀ i j, corners s p i j n = 1) ∨
    8 ≤ (visitTimes s p n).length := by
  obtain ⟨ha,hb,hc⟩ := odd_quadrant hd ho he hr hs ht
  have hq : s.board p = (run s n).board p := by
    apply Classical.byContradiction
    intro h
    have := (hr p ((he p).mpr ⟨by simp [NE],h⟩)).1
    omega
  by_cases h : (visitTimes s p n).length = 4
  · exact Or.inl ⟨h,unique_corner s p n h hq ha⟩
  · right;omega

theorem footprint {p : Point} {s : State} {n w h : Nat} {xs : List Point}
    (hd : xs.Nodup) (ho : xs.length%2 = 1) (he : Exact p s (run s n) xs)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    let ps := block p w h ++ rim p w h ++ xs
    ps.Nodup ∧ (∀ q ∈ ps, NE p q) ∧
    4*(w*h) + 2*(w+h) + xs.length ≤ (ps.map fun q => (visitTimes s q n).length).sum := by
  obtain ⟨hnd,hpay⟩ := region_charge hd ho he hr hs ht hd (fun q hq => ((he q).mp hq).2)
  refine ⟨hnd,?_,hpay⟩
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · rcases List.mem_append.mp hq with hq|hq
    · have := block_spec hq
      unfold NE;omega
    · have := rim_spec hq
      unfold NE;omega
  · exact ((he q).mp hq).1

theorem fresh_area {p : Point} {s : State} {n w h : Nat} {xs : List Point}
    (hw : ∀ q, NE p q → s.board q = false)
    (hd : xs.Nodup) (ho : xs.length%2 = 1)
    (hb : ∀ q, q ∈ xs ↔ NE p q ∧ (run s n).board q = true)
    (hr : ∀ q ∈ xs, p.1 + w ≤ q.1 ∧ p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    (2*w+1)*(2*h+1) ≤ n := by
  refine odd_area hd ho ?_ hr hs ht
  intro q
  rw [hb]
  by_cases hh : NE p q
  · simp [hw q hh]
  · simp [hh]

theorem isolated {p q : Point} {s : State} {n w h : Nat}
    (he : ∀ r, NE p r ∧ s.board r ≠ (run s n).board r ↔ r=q)
    (hx : p.1 + w ≤ q.1) (hy : p.2 + h ≤ q.2)
    (hs : ¬ NE p s.pos) (ht : ¬ NE p (run s n).pos) :
    (2*w+1)*(2*h+1) ≤ n := by
  have hh : Exact p s (run s n) [q] := by intro r;simp [he r]
  refine odd_area (by simp) rfl hh ?_ hs ht
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact ⟨hx,hy⟩

end LangtonsAnt.ReadClock.Quadrant
