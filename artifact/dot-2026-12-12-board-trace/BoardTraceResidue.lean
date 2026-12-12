import PeriodicGrowthResidue

/-!
# Signed trail residues for arbitrary pairs of times

Use the mod-four head potential from PeriodicGrowthResidue with a
single-column (or single-row) test. No closure, periodic word or finite
initial support is assumed. The sum needs to cover only endpoint board
differences, not all intermediate visits.
-/
namespace LangtonsAnt.BoardTrace

/-- false selects columns, true selects rows. -/
def coord (b : Bool) (p : Point) : Int := if b then p.2 else p.1

def delta (X x : Int) : Int := if x = X then 1 else 0

def stair (X x : Int) : Int := if x < X then 0 else if x = X then 1 else 2

theorem stair_diff (X x : Int) :
    stair X (x+1) - stair X x = delta X x + delta X (x+1) := by
  unfold delta stair
  split <;> split <;> split <;> split <;> omega

def ray (b : Bool) (X : Int) (s : State) : Int :=
  if b then headPotY (delta X) (stair X) s.pos s.dir
  else headPot (delta X) (stair X) s.pos s.dir

theorem ray_step (b : Bool) (X : Int) (s : State) :
    (ray b X (step s) - ray b X s +
      turnSign (s.board s.pos) * checkerSign s.pos * delta X (coord b s.pos)) % 4 = 0 := by
  cases b
  · exact headPot_step (stair_diff X) _ _ _
  · exact headPotY_step (stair_diff X) _ _ _

def change (a c : Board) (p : Point) : Int := (if c p then 1 else 0) - (if a p then 1 else 0)

def dye (b : Bool) (X : Int) (a c : Board) (p : Point) : Int :=
  change a c p * checkerSign p * delta X (coord b p)

def stripe (b : Bool) (X : Int) (a c : Board) (xs : List Point) : Int :=
  (xs.map (dye b X a c)).sum

def Covers (a c : Board) (xs : List Point) : Prop :=
  ∀ p : Point, a p ≠ c p → p ∈ xs

theorem stripe_unaffected (b : Bool) (X : Int) (a c : Board) {q : Point} {xs : List Point}
    (hq : q ∉ xs) :
    stripe b X a (flip c q) xs = stripe b X a c xs := by
  unfold stripe
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have he : p ≠ q := fun h => hq (h ▸ hp)
  simp [dye,change,flip_other _ he]

theorem stripe_flip (b : Bool) (X : Int) (a c : Board) (q : Point) {xs : List Point}
    (hd : xs.Nodup) (hq : q ∈ xs) :
    stripe b X a (flip c q) xs = stripe b X a c xs +
      turnSign (c q) * checkerSign q * delta X (coord b q) := by
  induction xs with
  | nil => simp at hq
  | cons p xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have cons (r : Board) :
        stripe b X a r (p::xs) = dye b X a r p + stripe b X a r xs := rfl
    rw [cons,cons]
    rcases List.mem_cons.mp hq with hp | hq
    · subst p
      rw [stripe_unaffected b X a c hn]
      have hΔ : change a (flip c q) q = change a c q + turnSign (c q) := by
        cases hc : c q <;> simp [change,turnSign,hc] <;> omega
      unfold dye
      rw [hΔ,Int.add_mul,Int.add_mul]
      omega
    · have he : p ≠ q := fun h => hn (h.symm ▸ hq)
      rw [ih ht hq]
      simp [dye,change,flip_other _ he,Int.add_assoc]

/-- Signed board change on the chosen stripe equals the negative head
potential change modulo four. A duplicate-free superset of the actual
differences is enough, even if the endpoint boards are both infinite. -/
theorem stripe_run (b : Bool) (X : Int) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    (ray b X (run s n) - ray b X s + stripe b X s.board (run s n).board xs) % 4 = 0 := by
  induction n generalizing xs with
  | zero =>
    have hz : stripe b X s.board s.board xs = 0 := by
      clear hc hd
      induction xs with
      | nil => rfl
      | cons p xs ih =>
        change dye b X s.board s.board p + stripe b X s.board s.board xs = 0
        simp [ih,dye,change]
    rw [run_zero,hz]
    omega
  | succ n ih =>
    let r := run s n
    let q := r.pos
    let ys := if q ∈ xs then xs else q::xs
    have hdy : ys.Nodup := by
      by_cases he : q ∈ xs <;> simp [ys,he,hd]
    have hqy : q ∈ ys := by
      by_cases he : q ∈ xs <;> simp [ys,he]
    have hc' : Covers s.board r.board ys := by
      intro p hp
      by_cases he : p = q
      · exact he.symm ▸ hqy
      have hp' : p ∈ xs := hc p (by
        change s.board p ≠ flip r.board q p
        rwa [flip_other _ he])
      by_cases hq : q ∈ xs <;> simp [ys,hq,hp']
    have hys : stripe b X s.board (step r).board ys =
        stripe b X s.board (step r).board xs := by
      by_cases he : q ∈ xs
      · simp [ys,he]
      have heq : s.board q = (step r).board q :=
        Classical.byContradiction (fun h => he (hc q h))
      rw [show ys = q::xs by simp [ys,he]]
      change dye b X s.board (step r).board q + stripe b X s.board (step r).board xs = _
      simp [dye,change,heq]
    change (ray b X (step r) - ray b X s + stripe b X s.board (step r).board xs) % 4 = 0
    rw [← hys]
    have hi : (ray b X r - ray b X s + stripe b X s.board r.board ys) % 4 = 0 := ih hdy hc'
    have hflip : stripe b X s.board (step r).board ys = stripe b X s.board r.board ys +
        turnSign (r.board r.pos) * checkerSign r.pos * delta X (coord b r.pos) :=
      stripe_flip b X s.board r.board q hdy hqy
    rw [hflip]
    have := ray_step b X r
    omega

theorem stripe_window (b : Bool) (X : Int) (s : State) (m n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers (run s m).board (run s (m+n)).board xs) :
    (ray b X (run s (m+n)) - ray b X (run s m) +
      stripe b X (run s m).board (run s (m+n)).board xs) % 4 = 0 := by
  rw [run_add] at hc ⊢
  exact stripe_run b X _ _ hd hc

end LangtonsAnt.BoardTrace

