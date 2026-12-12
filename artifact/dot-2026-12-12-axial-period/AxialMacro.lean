import AxialCuts
import AxialScan

/-! Pair-step geometry and the remaining obligations at any search state. -/
namespace LangtonsAnt.AxialScan

theorem qzero (s : State) : qrun s 0 = s := rfl

theorem qone (s : State) : qrun s 1 = step (step s) := rfl

theorem qstep (s : State) (hs : s.dir.horizontal = true) :
    (step s).pos.1 = s.pos.1 ∧
    ((qrun s 1).pos.2 = s.pos.2+1 ∨ (qrun s 1).pos.2 = s.pos.2-1) ∧
    (((qrun s 1).dir = .east ∧ (qrun s 1).pos.1 = s.pos.1+1) ∨
     ((qrun s 1).dir = .west ∧ (qrun s 1).pos.1 = s.pos.1-1)) := by
  have ha : (step s).dir.horizontal = false := by
    change (turn (s.board s.pos) s.dir).horizontal = false
    cases hd : s.dir <;> rw [hd] at hs <;> cases s.board s.pos <;>
      first | rfl | contradiction
  have hb : (qrun s 1).dir.horizontal = true := by
    change (turn ((step s).board (step s).pos) (step s).dir).horizontal = true
    cases hd : (step s).dir <;> rw [hd] at ha <;> cases (step s).board (step s).pos <;>
      first | rfl | contradiction
  have hx : (step s).pos = move s.pos (step s).dir := rfl
  have hy : (qrun s 1).pos = move (step s).pos (qrun s 1).dir := rfl
  rw [hy, hx]
  cases hd : (step s).dir <;> rw [hd] at ha <;>
    cases he : (qrun s 1).dir <;> rw [he] at hb <;>
    first | contradiction | simp [move]

structure Motion (s : State) (n : Nat) : Prop where
  axis : (qrun s n).dir.horizontal = true
  dx : (qrun s n).pos.1 ≤ s.pos.1+n
  up : (qrun s n).pos.2 ≤ s.pos.2+n
  down : s.pos.2 ≤ (qrun s n).pos.2+n
  xy : ((qrun s n).pos.1 - s.pos.1 - ((qrun s n).pos.2 - s.pos.2))%2 = 0

theorem motion {s : State} (hs : s.dir.horizontal = true) (n : Nat) : Motion s n := by
  induction n with
  | zero => exact ⟨hs, by simp [qzero], by simp [qzero], by simp [qzero], by simp [qzero]⟩
  | succ n ih =>
    obtain ⟨ha, hx, hu, hd, hxy⟩ := ih
    obtain ⟨_, hv, hh⟩ := qstep _ ha
    constructor
    · rw [qadd]
      rcases hh with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> rfl
    all_goals rw [qadd]; omega

structure Window (s : State) (r m g k n l : Nat) : Prop where
  axis : s.dir.horizontal = true
  limit : r ≤ 52
  stage : g = 4 ∨ g = 8
  time : n ≤ r
  last : (qrun s n).pos = ((g:Int),0)
  pre : ∀ i, i < n → (qrun s i).pos.1 < (g:Int)
  next : g = 4 → l ≤ 52 ∧ (qrun s (n+l)).pos = (8,0) ∧
    ∀ i, i < n+l → (qrun s i).pos.1 < 8
  cost : tally (line 0) s (2*(n+l)) ≤ k
  early : ∀ j, m < j → j ≤ 3 → ∃ i, i ≤ n ∧ i + (52 - 13*j) ≤ r ∧
    (j:Int) ≤ (qrun s i).pos.1

variable {s : State} {r m g k n l : Nat}

theorem Start.window (h : Start s k m n) : Window s 52 m 4 k n n := by
  refine ⟨?_, by decide, .inl rfl, h.time, h.first, h.before,
    fun _ => ⟨h.time, h.second, h.prior⟩, h.west, ?_⟩
  · rw [h.dir]; rfl
  · intro j hj hj3
    obtain ⟨i, hi, ht, hx⟩ := h.early j hj hj3
    exact ⟨i, hi, by omega, hx⟩

theorem Window.advance (h : Window s r m g k n l) {t d m' a : Nat}
    (ht : t ≤ n) (hd : d ≤ t) (hm : m ≤ m')
    (hx : ∀ i, i < t → (qrun s i).pos.1 ≤ (m':Int))
    (ha : a ≤ tally (line 0) s (2*t)) :
    a ≤ k ∧ Window (qrun s t) (r-d) m' g (k-a) (n-t) l := by
  have hr := h.limit
  have hn := h.time
  have hc := h.cost
  rw [show 2*(n+l) = 2*t + 2*(n-t+l) by omega, tally_add] at hc
  refine ⟨by omega, (motion h.axis t).axis, by omega, h.stage, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← qadd, show t+(n-t) = n by omega, h.last]
  · intro i hi
    rw [← qadd]
    exact h.pre _ (by omega)
  · intro hg
    obtain ⟨hu, he, hp⟩ := h.next hg
    refine ⟨hu, ?_, ?_⟩
    · rw [← qadd, show t+(n-t+l) = n+l by omega, he]
    · intro i hi
      rw [← qadd]
      exact hp _ (by omega)
  · unfold qrun
    omega
  · intro j hj hj3
    obtain ⟨i, hi, hb, he⟩ := h.early j (by omega) hj3
    have hit : t ≤ i := by
      apply Nat.le_of_not_gt
      intro hlt
      have := hx i hlt
      omega
    refine ⟨i-t, by omega, by omega, ?_⟩
    rw [← qadd, show t+(i-t) = i by omega]
    exact he

theorem Window.goal (h : Window s r m g k n l) : s.pos.1 = (g:Int) ↔ n = 0 := by
  constructor
  · intro hg
    apply Nat.eq_zero_of_not_pos
    intro hn
    have := h.pre 0 hn
    rw [qzero] at this
    omega
  · intro hn
    have := h.last
    rw [hn, qzero] at this
    rw [this]

theorem Window.second (h : Window s r m 4 k 0 l) : Window s 52 4 8 k l 0 := by
  obtain ⟨hu, he, hp⟩ := h.next rfl
  have hc := h.cost
  rw [Nat.zero_add] at he hp hc
  exact ⟨h.axis, by decide, .inr rfl, hu, he, hp, by intro h; contradiction, hc, by intro j hj hj3; omega⟩

theorem Window.y_range (h : Window s r m g k n l) :
    s.pos.2 ≤ (r:Int) ∧ -(r:Int) ≤ s.pos.2 := by
  obtain ⟨_,_,hu,hd,_⟩ := motion h.axis n
  rw [h.last] at hu hd
  dsimp only at hu hd
  have := h.time
  omega

theorem Window.deadline (h : Window s r m g k n l) {v : Nat} (hv : m ≤ v) :
    (need g v : Int) ≤ (r:Int) + s.pos.1 := by
  unfold need
  split
  · have hx := (motion h.axis n).dx
    rw [h.last] at hx
    dsimp only at hx
    have := h.time
    omega
  · rename_i hsmall
    rw [Nat.ble_eq] at hsmall
    obtain ⟨i, _, ht, hi⟩ := h.early (v+1) (by omega) (by omega)
    have := (motion h.axis i).dx
    omega

/-- Upon entering the negative half-plane, the window forces a return
at a pair boundary, from exactly one column left of the frontier. -/
theorem Window.returning (h : Window s r m g k n l) (hx : s.pos.1 = -1) :
    ∃ t, t ≤ n ∧ (qrun s t).pos.1 = 0 ∧ (qrun s t).dir = .east ∧
      ∀ i, i < t → (qrun s i).pos.1 < 0 := by
  have hh : 0 ≤ (qrun s n).pos.1 := by rw [h.last]; simp
  obtain ⟨t, ht, hmin⟩ := exists_least (p := fun i => 0 ≤ (qrun s i).pos.1)
    (n+1) n (by omega) hh
  have ht' : t ≤ n := Nat.le_of_not_gt (fun hlt => hmin n hlt hh)
  have hp : ∀ i, i < t → (qrun s i).pos.1 < 0 :=
    fun i hi => Int.lt_of_not_ge (hmin i hi)
  cases t with
  | zero => rw [qzero] at ht; omega
  | succ t =>
    have hu := hp t (by omega)
    refine ⟨t+1, ht', ?_, ?_, hp⟩ <;> rw [qadd] at ht ⊢
    · have := (qstep _ (motion h.axis t).axis).2.2
      omega
    · rcases (qstep _ (motion h.axis t).axis).2.2 with hh | hh
      · exact hh.1
      · omega

def Box (p : Point) := 0 ≤ p.1 ∧ -64 ≤ p.2 ∧ p.2 < 64

def slot (p : Point) := 128*p.1.toNat + (p.2+64).toNat

def Agree (b : Board) (bits : Nat) : Prop :=
  ∀ p, Box p → b p = bits.testBit (slot p)

theorem slot_inj {p q : Point} (hp : Box p) (hq : Box q)
    (he : slot p = slot q) : p = q := by
  unfold Box at hp hq
  unfold slot at he
  apply Prod.ext <;> omega

theorem agree_flip {b : Board} {bits : Nat} (h : Agree b bits) {p : Point}
    (hp : Box p) : Agree (flip b p) (bits ^^^ 2^slot p) := by
  intro q hq
  by_cases he : q = p
  · subst q
    simp [Nat.testBit_xor, h p hp]
  · have hs : slot p ≠ slot q := fun e => he (slot_inj hp hq e).symm
    simp [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hs, h q hq, he]

theorem agree_outside {bits t : Nat} (ha : Agree s.board bits)
    (hs : s.dir.horizontal = true) (hp : ∀ i, i < t → (qrun s i).pos.1 < 0) :
    Agree (qrun s t).board bits := by
  intro p hbox
  have hx : 0 ≤ p.1 := hbox.1
  have hu : ∀ i, i < 2*t → (run s i).pos ≠ p := by
    intro i hi he
    have hl := hp (i/2) (by omega)
    rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with hh | hh
    · rw [hh] at he
      unfold qrun at hl
      rw [he] at hl
      omega
    · rw [hh, run_succ] at he
      have hm := (qstep _ (motion hs (i/2)).axis).1
      unfold qrun at hm hl
      rw [he] at hm
      omega
  rw [qrun, RecordFront.no_visit s p _ hu]
  exact ha p hbox

def Supports (k : Nat) (q : Node) : Prop :=
  ∃ s : State, s.pos.1 = 0 ∧ s.pos.2+64 = (q.y:Int) ∧ s.dir = .east ∧
    Agree s.board q.bits ∧ ∃ n l, Window s q.r q.m q.g k n l

theorem Start.supports (h : Start s k m n) : Supports k (root m) := by
  refine ⟨s, by rw [h.pos], by rw [h.pos]; rfl, h.dir, ?_, n, n, h.window⟩
  intro p hp
  rw [h.white _ hp.1]
  exact (Nat.zero_testBit _).symm

theorem jump_index (q : Node) (y : Int) (hy : -64 ≤ y)
    (hodd : (y+64-q.y)%2 = 1)
    (hfit : (y+64-q.y).natAbs + need q.g q.m ≤ q.r) :
    ∃ i, i < count q ∧ (y+64 = ((jump q i).y : Int)) ∧
      (jump q i).r = q.r - (y+64-q.y).natAbs := by
  let d := (y+64-q.y).natAbs
  have ho : d % 2 = 1 := by unfold d; omega
  by_cases hh : y+64 < q.y
  · refine ⟨d-1, ?_, ?_, ?_⟩ <;> simp only [count, jump, beq_iff_eq, d] <;>
      first | omega | split <;> omega
  · refine ⟨d, ?_, ?_, ?_⟩ <;> simp only [count, jump, beq_iff_eq, d] <;>
      first | omega | split <;> omega

theorem jump_supports {q : Node} (h : Window s q.r q.m q.g k n l)
    (hx : s.pos.1 = -1) (hy : s.pos.2+64 = (q.y:Int))
    (ha : Agree s.board q.bits) : ∃ i, i < count q ∧ Supports k (jump q i) := by
  obtain ⟨t, ht, he, hd, hp⟩ := h.returning hx
  let y := (qrun s t).pos.2
  let d := (y+64-q.y).natAbs
  have hm := motion h.axis t
  have hodd : (y+64-q.y)%2 = 1 := by
    have := hm.xy
    unfold y
    omega
  have hdt : d ≤ t := by
    have := hm.up
    have := hm.down
    unfold d y
    omega
  have hnext := (h.advance (m' := q.m) (a := 0) ht hdt (Nat.le_refl _)
    (fun i hi => by have := hp i hi; omega) (Nat.zero_le _)).2
  have hneed := hnext.deadline (Nat.le_refl q.m)
  have hlow : -64 ≤ y := by
    have := hnext.y_range
    have := hnext.limit
    unfold y
    omega
  have hu : d + need q.g q.m ≤ q.r := by
    have := h.time
    omega
  obtain ⟨i, hi, hz, hr⟩ := jump_index q y hlow hodd hu
  refine ⟨i, hi, qrun s t, he, hz, hd, agree_outside ha h.axis hp, n-t, l, ?_⟩
  rw [hr]
  exact hnext

end LangtonsAnt.AxialScan

