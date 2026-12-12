import HammingThree

/-!
# A virgin two-column corner remembers a second mark

Crop a 2 × 3 patch at (0,0),…,(1,2). The ant may enter from the west
or the south arbitrarily often, but cannot use the north or east sides.
If the patch starts white, and the left column finishes white with the
NE corner black, then (1,0) is black and (1,1) white.

The accepted masks are an inductive superset of possible masks while
outside. Every permitted re-entry either hits a forbidden wall or
returns to the outside with an accepted mask in at most six steps.
The finite closure calculation is performed by the kernel.
-/
namespace LangtonsAnt.VirginCorner

def Inside (p : Point) := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2

def Legal (p : Point) := p.1 ≤ 1 ∧ (0 ≤ p.1 → p.2 ≤ 2)

private instance (p : Point) : Decidable (Inside p) := by unfold Inside;infer_instance
private instance (p : Point) : Decidable (Legal p) := by unfold Legal;infer_instance

private structure Tiles where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

private def draw (b : Board) : Tiles :=
  ⟨b (0,0),b (1,0),b (0,1),b (1,1),b (0,2),b (1,2)⟩

private def read (t : Tiles) (p : Point) :=
  if p = (0,0) then t.a else if p = (1,0) then t.b else
  if p = (0,1) then t.c else if p = (1,1) then t.d else
  if p = (0,2) then t.e else t.f

private def toggle (t : Tiles) (p : Point) : Tiles :=
  ⟨if (0,0) = p then !t.a else t.a,if (1,0) = p then !t.b else t.b,
   if (0,1) = p then !t.c else t.c,if (1,1) = p then !t.d else t.d,
   if (0,2) = p then !t.e else t.e,if (1,2) = p then !t.f else t.f⟩

private def accept (a : Int) (t : Tiles) : Bool :=
  let m := t.a.toNat + 2*t.b.toNat + 4*t.c.toNat + 8*t.d.toNat +
    16*t.e.toNat + 32*t.f.toNat
  if a = 0 then [0,2,3,4,5,6,7,34,38,39,44,45,46,47].contains m
  else [0,1,8,9,11,16,17,20,21,24,25,26,27,28,29,31].contains m

private def check (a : Int) : Nat → Tiles → Point → Direction → Bool
  | 0,t,p,_ => !decide (Legal p) || (!decide (Inside p) && accept a t)
  | n+1,t,p,d =>
    if ¬ Legal p then true
    else if Inside p then
      let e := turn (read t p) d
      check a n (toggle t p) (move p e) e
    else accept a t

private def tests (t : Tiles) : Bool :=
  (!accept 0 t || (check 0 6 t (0,1) .east && check 0 6 t (0,0) .north)) &&
  (!accept 1 t || (check 1 6 t (0,0) .east && check 1 6 t (0,2) .east &&
    check 1 6 t (1,0) .north))

private theorem closure (t : Tiles) : tests t = true := by
  obtain ⟨a,b,c,d,e,f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

private theorem end_mask (a : Int) (b d : Bool) (h : accept a ⟨false,b,false,d,false,true⟩ = true) :
    b = true ∧ d = false := by
  unfold accept at h
  split at h <;> cases b <;> cases d <;> simp_all

private theorem point_cases {p : Point} (h : Inside p) :
    p = (0,0) ∨ p = (1,0) ∨ p = (0,1) ∨ p = (1,1) ∨ p = (0,2) ∨ p = (1,2) := by
  unfold Inside at h
  simp only [Prod.ext_iff]
  omega

private theorem read_draw (b : Board) {p : Point} (h : Inside p) : read (draw b) p = b p := by
  rcases point_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem draw_outside (b : Board) {p : Point} (h : ¬ Inside p) :
    draw (flip b p) = draw b := by
  have hh (q : Point) (hq : Inside q) : flip b p q = b q :=
    flip_other _ (fun he => h (he ▸ hq))
  unfold draw
  rw [hh (0,0) (by decide),hh (1,0) (by decide),hh (0,1) (by decide),
    hh (1,1) (by decide),hh (0,2) (by decide),hh (1,2) (by decide)]

private def Safe (u : State) := ∃ m, check (axisParity u) m (draw u.board) u.pos u.dir = true

private theorem outside {u : State} (hl : Legal u.pos) (ho : ¬ Inside u.pos) :
    Safe u ↔ accept (axisParity u) (draw u.board) = true := by
  constructor
  · rintro ⟨m,hm⟩
    cases m <;> simpa [check,ho,hl] using hm
  · exact fun h => ⟨0,by simp [check,hl,ho,h]⟩

private theorem entries {p q : Point} {d : Direction}
    (h : move p d = q) (hl : Legal p) (ho : ¬ Inside p) (hi : Inside q) :
    (q = (0,1) ∧ d = .east) ∨ (q = (0,0) ∧ d = .north) ∨ (q = (0,0) ∧ d = .east) ∨
    (q = (0,2) ∧ d = .east) ∨ (q = (1,0) ∧ d = .north) := by
  subst q
  cases d <;> simp [move,Legal,Inside,Prod.ext_iff] at hl ho hi ⊢ <;> omega

private theorem from_outside {p : Point} {v : State} (h : move p v.dir = v.pos)
    (hl : Legal p) (ho : ¬ Inside p) (hi : Inside v.pos)
    (ha : accept (axisParity v) (draw v.board) = true) : Safe v := by
  obtain ⟨b,q,d⟩ := v
  have ht := closure (draw b)
  simp only [tests,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ht
  refine ⟨6,?_⟩
  rcases entries h hl ho hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change accept 0 (draw b) = true at ha
    exact (ht.1.resolve_left (by simp [ha])).1
  · change accept 0 (draw b) = true at ha
    exact (ht.1.resolve_left (by simp [ha])).2
  · change accept 1 (draw b) = true at ha
    exact (ht.2.resolve_left (by simp [ha])).1.1
  · change accept 1 (draw b) = true at ha
    exact (ht.2.resolve_left (by simp [ha])).1.2
  · change accept 1 (draw b) = true at ha
    exact (ht.2.resolve_left (by simp [ha])).2

private theorem step_safe {u : State} (h : Safe u) (hl : Legal u.pos) (hn : Legal (step u).pos) :
    Safe (step u) := by
  by_cases hi : Inside u.pos
  · obtain ⟨m,hm⟩ := h
    cases m with
    | zero => simp [check,hi,hl] at hm
    | succ m =>
      refine ⟨m,?_⟩
      rw [check,ite_eq_right (show ¬ ¬ Legal u.pos from fun h => h hl),ite_eq_left hi,read_draw _ hi] at hm
      rw [axisParity_step]
      exact hm
  · have ha : accept (axisParity (step u)) (draw (step u).board) = true := by
      rw [axisParity_step]
      change accept _ (draw (flip u.board u.pos)) = _
      rw [draw_outside _ hi]
      exact (outside hl hi).mp h
    by_cases he : Inside (step u).pos
    · exact from_outside rfl hl hi he ha
    · exact (outside hn he).mpr ha

theorem base_patch (s : State) (n : Nat)
    (hs : s.pos.1 < 0) (ht : (run s n).pos.1 < 0)
    (hi : ∀ p, Inside p → s.board p = false)
    (hl : ∀ i ≤ n, Legal (run s i).pos)
    (hc : ∀ y : Int, 0 ≤ y → y ≤ 2 → (run s n).board (0,y) = false)
    (hp : (run s n).board (1,2) = true) :
    (run s n).board (1,0) = true ∧ (run s n).board (1,1) = false := by
  have h (i : Nat) (hii : i ≤ n) : Safe (run s i) := by
    induction i with
    | zero =>
      apply (outside (hl 0 (by omega)) (by rw [run_zero];unfold Inside;omega)).mpr
      rw [run_zero,draw,hi _ (by decide),hi _ (by decide),hi _ (by decide),
        hi _ (by decide),hi _ (by decide),hi _ (by decide)]
      unfold accept;split <;> rfl
    | succ i ih => exact step_safe (ih (by omega)) (hl _ (by omega)) (hl _ hii)
  have hm := (outside (hl n (Nat.le_refl _)) (by unfold Inside;omega)).mp (h _ (Nat.le_refl _))
  rw [draw,hc 0 (by decide) (by decide),hc 1 (by decide) (by decide),
    hc 2 (by decide) (by decide),hp] at hm
  exact end_mask _ _ _ hm

end LangtonsAnt.VirginCorner
