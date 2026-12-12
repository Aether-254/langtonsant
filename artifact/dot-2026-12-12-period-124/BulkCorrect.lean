import BulkCore

/-!
# Whole-matrix max-plus closure

The projected row model bounds every digit of each live row. As a
consequence a complete Floyd–Warshall sweep can be performed by a
single packed matrix update; false candidates need no range assumption.
-/

namespace LangtonsAnt.RankPorts.Packed.Bulk

theorem Good.limit {n : Nat} {m : Table} (h : Good n m) :
    pack n m ≤ 32768*(ones n*spread n m.length) := by
  induction m with
  | nil => simp [pack, spread]
  | cons r rs ih =>
    rw [List.length_cons, pack_cons, spread_succ, Nat.mul_add, Nat.mul_one, Nat.mul_add,
      Nat.mul_left_comm (ones n) (stride n), Nat.mul_left_comm 32768 (stride n)]
    exact Nat.add_le_add (h _ List.mem_cons_self) (Nat.mul_le_mul_left _ (ih h.tail))

theorem advanceAll_cons {n r a p c col u : Nat}
    (hr : r ≤ 32768 * ones n) (hp : p ≤ 32768*ones n)
    (ha : a < 32768) (hu : u ≤ 32768*(ones n*c)) :
    advanceAll (ones n) (1+stride n*c) p (a+stride n*col) (r+stride n*u) =
      advance (ones n) a p r + stride n*advanceAll (ones n) c p col u := by
  let h := ones n
  let w := stride n
  let x := (49152+a)*h + p
  let y := 49152*(h*c) + h*col + c*p
  have hr' : r ≤ x := by
    unfold x h
    rw [Nat.add_mul]
    omega
  have hu' : u ≤ y := by
    unfold y h
    omega
  have hd : x-r < stride n := by
    have h₁ := Nat.mul_le_mul_right (ones n) (show a ≤ 32768 by omega)
    unfold x h
    rw [Nat.add_mul, base_eq]
    omega
  have he : 49152*(h*(1+w*c)) + h*(a+w*col) + (1+w*c)*p = x+w*y := by
    unfold x y
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    ac_rfl
  have he' : 49152*(h*(1+w*c)) + h*(a+w*col) + (1+w*c)*p - (r+w*u) =
      x-r+w*(y-u) := by
    rw [he, Nat.mul_sub]
    have := Nat.mul_le_mul_left w hu'
    omega
  change r+w*u + delta (h*(1+w*c))
      (49152*(h*(1+w*c)) + h*(a+w*col) + (1+w*c)*p - (r+w*u)) =
    r + delta h (x-r) + w*(u + delta (h*c) (y-u))
  rw [he', Nat.mul_add h, Nat.mul_one, Nat.mul_left_comm h w,
    splitDelta hd, Nat.mul_add]
  unfold h w
  ac_rfl

theorem Good.relax_map {n k p : Nat} {m : Table} (h : Good n m)
    (hp : p ≤ 32768*ones n) (ha : ∀ r ∈ m, digit r k < 32768) :
    advanceAll (ones n) (spread n m.length) p
      (pack n (m.map fun r => digit r k)) (pack n m) =
      pack n (m.map fun r => advance (ones n) (digit r k) p r) := by
  induction m with
  | nil => simp [pack, spread, advanceAll, delta]
  | cons r rs ih =>
    rw [List.length_cons, List.map_cons, List.map_cons, pack_cons, pack_cons, pack_cons,
      spread_succ, advanceAll_cons (h _ List.mem_cons_self) hp (ha _ List.mem_cons_self)
        h.tail.limit, ih h.tail (fun v hv => ha v (List.mem_cons_of_mem _ hv))]

theorem all_rows {ts : List Int} {m : Table} (h : Model ts m) :
    ∀ r ∈ m, ∃ t, Holds t ts r := by
  intro r hr
  obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hr
  have hr := h.row i (by rw [← h.size]; exact hi)
  rw [pick_eq hi, hi'] at hr
  exact ⟨_,hr⟩

theorem good {ts : List Int} {m : Table} (h : Model ts m) : Good ts.length m := by
  intro r hr
  obtain ⟨_,hh⟩ := all_rows h r hr
  exact hh.limit

theorem relax_eq {ts : List Int} {m : Table} (h : Model ts m)
    {k : Nat} (hk : k < ts.length) :
    relax ts.length (ones ts.length) (spread ts.length ts.length) k (pack ts.length m) =
      pack ts.length (sweep (ones ts.length) k m) := by
  have hh := good h
  have hk' : k < m.length := by rw [h.size]; exact hk
  unfold relax sweep
  rw [hh.extract_eq hk', show spread ts.length ts.length = spread ts.length m.length by rw [h.size]]
  rw [hh.liftCol_eq hk]
  apply hh.relax_map (h.row _ hk).limit
  intro r hr
  obtain ⟨_,hs⟩ := all_rows h r hr
  exact (hs.at_digit hk).2

theorem close_ok {ts : List Int} {m : Table} (h : Model ts m) :
    Model ts (Bulk.close m) := by
  rw [Bulk.close, h.size]
  suffices ∀ k ≤ ts.length, ∀ r, Model ts r →
      Model ts (unpack ts.length (steps ts.length (ones ts.length)
        (spread ts.length ts.length) k (pack ts.length r))) from
    this ts.length (Nat.le_refl _) m h
  intro k
  induction k with
  | zero =>
    intro _ r hr
    rw [steps, (good hr).unpack_pack hr.size]
    exact hr
  | succ k ih =>
    intro hk r hr
    rw [steps, relax_eq hr (by omega)]
    exact ih (by omega) _ (hr.sweep_ok (by omega : k < ts.length))

end LangtonsAnt.RankPorts.Packed.Bulk
