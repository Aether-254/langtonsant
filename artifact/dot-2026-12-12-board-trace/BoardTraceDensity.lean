import BoardTraceDistance

/-!
# A two-cell density bound on every crossed stripe

On each column strictly between any two horizontal head coordinates the
signed checkerboard change is two modulo four. The same holds for rows.
If that stripe was initially white, at least two black cells of a common
checkerboard parity are present on it at the later time.
-/
namespace LangtonsAnt.BoardTrace

def Between (X a c : Int) : Prop := (a < X ∧ X < c) ∨ (c < X ∧ X < a)

theorem ray_before (b : Bool) (X : Int) (s : State) (h : coord b s.pos < X) :
    ray b X s % 4 = 0 := by
  have hm : coord b (middle s) ≤ 2 * coord b s.pos + 1 := by
    cases b <;> cases hd : s.dir <;> simp [coord,middle,move,hd] <;> omega
  have he := ray_fold b X s
  unfold fold4 clip remainder at he
  omega

theorem ray_after (b : Bool) (X : Int) (s : State) (h : X < coord b s.pos) :
    ray b X s % 4 = 2 := by
  have hm : 2 * coord b s.pos - 1 ≤ coord b (middle s) := by
    cases b <;> cases hd : s.dir <;> simp [coord,middle,move,hd] <;> omega
  have he := ray_fold b X s
  unfold fold4 clip remainder at he
  omega

theorem crossed_residue (b : Bool) (X : Int) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs)
    (hx : Between X (coord b s.pos) (coord b (run s n).pos)) :
    stripe b X s.board (run s n).board xs % 4 = 2 := by
  have hm := stripe_run b X s n hd hc
  rcases hx with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have := ray_before b X _ ha
    have := ray_after b X _ hb
    omega
  · have := ray_before b X _ ha
    have := ray_after b X _ hb
    omega

theorem crossed_two (b : Bool) (X : Int) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs)
    (hx : Between X (coord b s.pos) (coord b (run s n).pos)) :
    2 ≤ tally b X xs := by
  have := crossed_residue b X s n hd hc hx
  have := stripe_bound b X s.board (run s n).board xs
  omega

theorem run_cover (s : State) (n : Nat) :
    ∃ xs : List Point, xs.Nodup ∧ Covers s.board (run s n).board xs := by
  induction n with
  | zero =>
    refine ⟨[],List.nodup_nil,?_⟩
    intro p hp
    exact (hp rfl).elim
  | succ n ih =>
    obtain ⟨xs,hd,hc⟩ := ih
    let q := (run s n).pos
    let ys := if q ∈ xs then xs else q::xs
    refine ⟨ys,?_,?_⟩
    · by_cases h : q ∈ xs <;> simp [ys,h,hd]
    · intro p hp
      by_cases he : p = q
      · by_cases h : q ∈ xs <;> simp [he,ys,h]
      · change s.board p ≠ flip (run s n).board q p at hp
        rw [flip_other _ he] at hp
        have hh := hc p hp
        by_cases h : q ∈ xs <;> simp [ys,h,hh]

def lit (b : Bool) (X k : Int) (c : Board) (xs : List Point) : List Point :=
  xs.filter fun p => decide (coord b p = X ∧ c p = true ∧ checkerSign p = k)

theorem white_stripe (b : Bool) (X : Int) (a c : Board) (xs : List Point)
    (h : ∀ p, coord b p = X → a p = false) :
    stripe b X a c xs = ((lit b X 1 c xs).length : Int) - (lit b X (-1) c xs).length := by
  induction xs with
  | nil => simp [stripe,lit]
  | cons p xs ih =>
    change dye b X a c p + stripe b X a c xs = _
    rw [ih]
    by_cases he : coord b p = X
    · rcases checkerSign_eq_one_or_neg_one p with hk | hk <;>
        cases hc : c p <;> simp [lit,dye,change,delta,he,h p he,hc,hk] <;> omega
    · simp [lit,dye,delta,he]

/-- The initially-white condition is local to this single stripe. -/
theorem crossed_white_pair (b : Bool) (X : Int) (s : State) (n : Nat)
    (hx : Between X (coord b s.pos) (coord b (run s n).pos))
    (hwhite : ∀ p, coord b p = X → s.board p = false) :
    ∃ p q : Point, p ≠ q ∧ coord b p = X ∧ coord b q = X ∧
      (run s n).board p = true ∧ (run s n).board q = true ∧
      checkerSign p = checkerSign q := by
  obtain ⟨xs,hd,hc⟩ := run_cover s n
  have hh := crossed_residue b X s n hd hc hx
  rw [white_stripe _ _ _ _ _ hwhite] at hh
  let c := (run s n).board
  obtain ⟨k,hk⟩ : ∃ k : Int, 2 ≤ (lit b X k c xs).length := by
    by_cases hv : 2 ≤ (lit b X 1 c xs).length
    · exact ⟨1,hv⟩
    · exact ⟨-1,by dsimp [c] at *;omega⟩
  have hn : (lit b X k c xs).Nodup := hd.filter _
  cases hl : lit b X k c xs with
  | nil => simp [hl] at hk
  | cons p ps =>
    cases ps with
    | nil => simp [hl] at hk
    | cons q qs =>
      have hp : p ∈ lit b X k c xs := by simp [hl]
      have hq : q ∈ lit b X k c xs := by simp [hl]
      rw [hl] at hn
      have hne : p ≠ q := by
        intro he
        exact (List.nodup_cons.mp hn).1 (by simp [he])
      simp only [lit,List.mem_filter,decide_eq_true_eq] at hp hq
      exact ⟨p,q,hne,hp.2.1,hq.2.1,hp.2.2.1,hq.2.2.1,hp.2.2.2.trans hq.2.2.2.symm⟩

private theorem trim (xs : List Point) :
    ∃ ys : List Point, ys.Nodup ∧ (∀ p, p ∈ ys ↔ p ∈ xs) ∧ ys.length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨[],List.nodup_nil,fun _ => Iff.rfl,Nat.le_refl _⟩
  | cons p xs ih =>
    obtain ⟨ys,hd,hm,hl⟩ := ih
    by_cases hp : p ∈ ys
    · refine ⟨ys,hd,?_,by simp;omega⟩
      intro q
      by_cases he : q = p
      · simp [he,hp]
      · simp [he,hm]
    · exact ⟨p::ys,List.nodup_cons.mpr ⟨hp,hd⟩,fun q => by simp [hm],by simp [hl]⟩

/-- Endpoint black counts pay for displacement, without assuming the
two black lists are sorted or duplicate free. -/
theorem black_displacement (b : Bool) (s : State) (n : Nat) {xs ys : List Point}
    (hx : ∀ p, s.board p = true → p ∈ xs)
    (hy : ∀ p, (run s n).board p = true → p ∈ ys) :
    (coord b (middle (run s n)) - coord b (middle s)).natAbs ≤ xs.length + ys.length := by
  obtain ⟨zs,hd,hm,hl⟩ := trim (xs++ys)
  have hc : Covers s.board (run s n).board zs := by
    intro p hp
    rw [hm,List.mem_append]
    cases ha : s.board p <;> cases hb : (run s n).board p
    · exact (hp (ha.trans hb.symm)).elim
    · exact Or.inr (hy p hb)
    · exact Or.inl (hx p ha)
    · exact (hp (ha.trans hb.symm)).elim
  rw [List.length_append] at hl
  exact Nat.le_trans (midpoint_distance b s n hd hc) hl

end LangtonsAnt.BoardTrace

