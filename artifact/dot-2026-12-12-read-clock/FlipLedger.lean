import BoardTraceResidue

/-!
# Endpoint ledger for linear flip invariants

Only changed cells of nonzero weight must be covered. The trajectory
can visit arbitrarily many other cells, and both endpoint boards may
have infinite support.
-/
namespace LangtonsAnt.ReadClock
open BoardTrace

def Records (W : Point → Int) (a b : Board) (xs : List Point) : Prop :=
  ∀ p, W p ≠ 0 → a p ≠ b p → p ∈ xs

theorem records_of_covers {W : Point → Int} {a b : Board} {xs : List Point}
    (h : Covers a b xs) : Records W a b xs :=
  fun p _ hp => h p hp

def bill (W : Point → Int) (a b : Board) (xs : List Point) : Int :=
  (xs.map (fun p => change a b p * W p)).sum

theorem bill_cons (W : Point → Int) (a b : Board) (p : Point) (xs : List Point) :
    bill W a b (p::xs) = change a b p * W p + bill W a b xs := by rfl

private theorem unchanged (W : Point → Int) (a c : Board) {q : Point} {xs : List Point}
    (hq : q ∉ xs) :
    bill W a (flip c q) xs = bill W a c xs := by
  unfold bill
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have he : p ≠ q := fun h => hq (h ▸ hp)
  simp [change,flip_other _ he]

private theorem add_flip (W : Point → Int) (a c : Board) (q : Point) {xs : List Point}
    (hd : xs.Nodup) (hq : q ∈ xs) :
    bill W a (flip c q) xs = bill W a c xs + turnSign (c q) * W q := by
  induction xs with
  | nil => simp at hq
  | cons p xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [bill_cons,bill_cons]
    rcases List.mem_cons.mp hq with hp | hq
    · subst p
      rw [unchanged W a c hn]
      have hΔ : change a (flip c q) q = change a c q + turnSign (c q) := by
        cases hc : c q <;> simp [change,turnSign,hc] <;> omega
      rw [hΔ,Int.add_mul]
      omega
    · have he : p ≠ q := fun h => hn (h.symm ▸ hq)
      rw [ih ht hq]
      simp [change,flip_other _ he,Int.add_assoc]

/-- Integrate a one-step law using only a finite cover at the endpoints. -/
theorem ledger (s : State) (m : Int) (W : Point → Int)
    (H : State → Int) (f : Nat → Int) (hz : f 0 = 0)
    (hs : ∀ k, (f (k+1)-f k + H (run s (k+1)) - H (run s k) -
      turnSign ((run s k).board (run s k).pos) * W (run s k).pos) % m = 0)
    (n : Nat) {xs : List Point} (hd : xs.Nodup)
    (hc : Records W s.board (run s n).board xs) :
    (f n + H (run s n) - H s - bill W s.board (run s n).board xs) % m = 0 := by
  induction n generalizing xs with
  | zero =>
    have he : bill W s.board s.board xs = 0 := by
      clear hd hc
      induction xs with
      | nil => rfl
      | cons p xs ih => rw [bill_cons,ih];simp [change]
    rw [run_zero,he,hz]
    simp
  | succ n ih =>
    let r := run s n
    let q := r.pos
    let ys := if q ∈ xs then xs else q::xs
    have hdy : ys.Nodup := by
      by_cases he : q ∈ xs <;> simp [ys,he,hd]
    have hqy : q ∈ ys := by
      by_cases he : q ∈ xs <;> simp [ys,he]
    have hc' : Records W s.board r.board ys := by
      intro p hw hp
      by_cases he : p = q
      · exact he.symm ▸ hqy
      have hp' : p ∈ xs := hc p hw (by
        change s.board p ≠ flip r.board q p
        rwa [flip_other _ he])
      by_cases hq : q ∈ xs <;> simp [ys,hq,hp']
    have hys : bill W s.board (run s (n+1)).board ys =
        bill W s.board (run s (n+1)).board xs := by
      by_cases he : q ∈ xs
      · simp [ys,he]
      rw [show ys = q::xs by simp [ys,he],bill_cons]
      by_cases hw : W q = 0
      · simp [hw]
      have heq : s.board q = (run s (n+1)).board q :=
        Classical.byContradiction (fun h => he (hc q hw h))
      rw [show change s.board (run s (n+1)).board q = 0 by unfold change;rw [heq];omega]
      simp
    have hflip : bill W s.board (run s (n+1)).board ys =
        bill W s.board (run s n).board ys +
          turnSign ((run s n).board (run s n).pos) * W (run s n).pos :=
      add_flip W s.board r.board q hdy hqy
    rw [← hys,hflip]
    have hi := ih hdy hc'
    have ht := hs n
    have he : (f (n+1) + H (run s (n+1)) - H s -
        (bill W s.board (run s n).board ys + turnSign ((run s n).board (run s n).pos) *
          W (run s n).pos)) =
        (f n + H (run s n) - H s - bill W s.board (run s n).board ys) +
        (f (n+1)-f n + H (run s (n+1)) - H (run s n) -
          turnSign ((run s n).board (run s n).pos) * W (run s n).pos) := by omega
    rw [he,Int.add_emod,hi,ht]
    simp

end LangtonsAnt.ReadClock
