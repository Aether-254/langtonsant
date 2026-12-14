import ReturnLeak

/-!
# A common Hamming budget for peaks on distinct rows

Endpoint corrections can be charged once globally, not on every row.
One may choose a different test edge on each tested row.
-/
namespace LangtonsAnt.Returns
open DiagonalStrip

def tokens (s : State) (n : Nat) (xs : List Point) : List Point :=
  s.pos :: s.pos :: (run s n).pos :: xs

def gate (s : State) (p : Point) (n : Nat) :=
  changed s (run s n) p + 2 * tick s p + tick (run s n) p

theorem tokens_pay {s : State} {n : Nat} {xs : List Point} (p : Point)
    (hc : s.board p ≠ (run s n).board p → p ∈ xs) :
    gate s p n ≤ (tokens s n xs).count p := by
  have h : changed s (run s n) p ≤ xs.count p := by
    unfold changed
    split
    · omega
    · rename_i h
      exact List.count_pos_iff.mpr (hc h)
  simp only [gate,tokens,List.count_cons,beq_iff_eq,tick];omega

def prominence (s : State) (n : Nat) (p : Point) :=
  2 * traffic s p.1 p.2 0 n - 2 * (upperTimes s p.2 (n+1)).length

theorem row_tokens {s : State} {n : Nat} (p : Point) {xs : List Point}
    (hc : ∀ q : Point, q.2 = p.2 → s.board q ≠ (run s n).board q → q ∈ xs) :
    prominence s n p ≤ ((tokens s n xs).filter (fun q => decide (q.2 = p.2))).length := by
  let ws := (tokens s n xs).filter (fun q => decide (q.2 = p.2))
  let us := upperSites s p.2 (n+1)
  have h (z : Int) : leak s (z,p.2) n ≤ (ws ++ us ++ us).count (z,p.2) := by
    have hh : gate s (z,p.2) n ≤ ws.count (z,p.2) := by
      unfold ws
      rw [List.count_filter (by simp)]
      exact tokens_pay _ (hc _ rfl)
    have hd : us.count (z,p.2) =
        (visitTimes s (move (z,p.2) .north) (n+1)).length := upper_count s z p.2 _
    unfold gate at hh
    simp only [List.count_append,leak];omega
  have he := sweep_row p.1 p.2 h
  simp only [List.length_append,us,upper_length] at he
  change 2 * traffic s p.1 p.2 0 n - 2 * (upperTimes s p.2 (n+1)).length ≤ ws.length
  omega

private theorem row_split (xs : List Point) (y : Int) :
    (xs.filter (fun p => decide (p.2 = y))).length +
    (xs.filter (fun p => decide (p.2 ≠ y))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : p.2 = y <;> simp [h] at ih ⊢ <;> omega

private theorem pooled (f : Point → Nat) (ps : List Point) (hs : (ps.map Prod.snd).Nodup)
    (xs : List Point)
    (h : ∀ p ∈ ps, f p ≤ (xs.filter (fun q => decide (q.2 = p.2))).length) :
    (ps.map f).sum ≤ xs.length := by
  induction ps generalizing xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.nodup_cons] at hs
    have hp := h p (by simp)
    have hu := ih hs.2 (xs.filter fun a => decide (a.2 ≠ p.2)) (by
      intro q hq
      have hn : q.2 ≠ p.2 := fun e => hs.1 (List.mem_map.mpr ⟨q,hq,e⟩)
      have he : (xs.filter (fun a => decide (a.2 ≠ p.2))).filter (fun a => decide (a.2 = q.2)) =
          xs.filter (fun a => decide (a.2 = q.2)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro a _
        by_cases ha : a.2 = q.2 <;> simp [ha,hn]
      rw [he];exact h q (by simp [hq]))
    rw [List.map_cons,List.sum_cons]
    have := row_split xs p.2
    omega

/-- Positive excesses at arbitrary horizontal edges, at most one
per row, are all paid from a single global endpoint budget. -/
theorem peaks_bound {s : State} {n : Nat} (ps : List Point)
    (hs : (ps.map Prod.snd).Nodup) {xs : List Point}
    (hc : ∀ p : Point, s.board p ≠ (run s n).board p → p ∈ xs) :
    (ps.map (prominence s n)).sum ≤ xs.length + 3 := by
  have := pooled (prominence s n) ps hs (tokens s n xs)
    (fun p _ => row_tokens p (fun q _ => hc q))
  simpa only [tokens,List.length_cons] using this

/-- Count repeated visits, not merely distinct sites. -/
def upperRay (s : State) (x y : Int) (b : Bool) (n : Nat) : List Point :=
  (upperSites s y n).filter fun q => if b then decide (x < q.1) else decide (q.1 ≤ x)

theorem leaking_ray {s : State} (b : Bool) (x y : Int) {n : Nat} {xs : List Point}
    (hc : ∀ q : Point, q.2 = y → Side b x q.1 →
       s.board q ≠ (run s n).board q → q ∈ xs) :
    traffic s x y 0 n ≤ xs.length + 2 * (upperRay s x y b (n+1)).length + 3 := by
  let us := upperRay s x y b (n+1)
  let ws := tokens s n xs
  have h (z : Int) (hz : Side b x z) :
      leak s (z,y) n ≤ (ws ++ us ++ us).count (z,y) := by
    have hh : gate s (z,y) n ≤ ws.count (z,y) := tokens_pay _ (hc _ rfl hz)
    have hd : us.count (z,y) = (visitTimes s (move (z,y) .north) (n+1)).length := by
      unfold us upperRay
      rw [List.count_filter (by cases b <;> simp [Side] at hz ⊢ <;> assumption)]
      exact upper_count s z y _
    unfold gate at hh
    simp only [List.count_append,leak];omega
  have he := sweep_ray h
  simp only [List.length_append,ws,us,tokens,List.length_cons] at he
  omega

theorem traffic_shift (s : State) (x y : Int) (T n : Nat) :
    traffic (run s T) x y 0 n = traffic s x y T n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [traffic,traffic,ih,Nat.zero_add,← run_add]

theorem window_hamming {s : State} (x y : Int) {T n : Nat} {xs : List Point}
    (hx : ∀ p : Point, p.2 = y → (run s T).board p ≠ (run s (T+n)).board p → p ∈ xs) :
    2 * traffic s x y T n ≤ xs.length + 2 * (upperTimes (run s T) y (n+1)).length + 3 := by
  rw [← traffic_shift]
  apply leaking_hamming
  rw [← run_add]
  exact hx

end LangtonsAnt.Returns
