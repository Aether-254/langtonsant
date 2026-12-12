import FreshBound

/-!
# A period bound from two neighboring east-entry streams

The potential is 0 west of the column, 2 east of it, and 2 or 1 at
the column according as the arrival axis is horizontal or vertical.
This counts a column's visits exactly without separately tracking west
crossings, including the contribution of the two endpoints of the prefix.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh
open EastExcursionReplay

def entryCap (W : Nat) : Nat :=
  max (mass (slots W 0) (quota W)) (mass (slots W 1) (quota W))

def coefficient (W : Nat) : Nat := 4 * entryCap W - 2

theorem length_filled {A : List Nat} {B : Int} {q : Nat → Nat}
    {n : Nat} {w : List Int} (h : w ∈ filled A B q n) : w.length = n := by
  induction n generalizing q w with
  | zero =>
    have h' : w = [] := by simpa only [filled,List.mem_singleton] using h
    rw [h']; rfl
  | succ n ih =>
    rw [filled] at h
    obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp h
    split at hh
    · contradiction
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
    rw [List.length_cons,ih hz]

theorem fresh_entries {s : State} {B X L : Int} {W : Nat}
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (h0 : s.pos.1 < L) (hw : ∀ p : Point, L ≤ p.1 → s.board p = false)
    (hx : L+W+1 ≤ X) (n : Nat) :
    (eastEntries X s n).length ≤ entryCap W := by
  let es := eastEntries X s n
  have hn : es.Nodup := List.filter_sublist.nodup List.nodup_range
  have hA (e : Nat) (he : e ∈ es) := mem_eastEntries.mp he
  have hB (h : Int) (hh : h ∈ es.map (height s)) :
      ∃ j ∈ slots W (phase s B), h = mark B j := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hh
    exact mem_slot hs (hA e he).2
  obtain ⟨z,hz⟩ := pad (slots_nodup _ _) hB
    (fun _ hj => symbol_quota hs h0 hw hx hn hA hj)
  have h := length_filled hz
  rw [List.length_append,List.length_map] at h
  change es.length ≤ entryCap W
  unfold entryCap
  rcases phase_cases s B with hr|hr <;> rw [hr] at h <;> omega

def pulse (x : Int) (s : State) : Nat :=
  if x < s.pos.1 then 2 else
  if s.pos.1 = x then (if s.dir.horizontal then 2 else 1) else 0

def feeEast (x : Int) (s : State) : Nat :=
  if s.pos.1 < x ∧ x ≤ (step s).pos.1 then 1 else 0

theorem pulse_step (x : Int) (s : State) :
    (if s.pos.1 = x then 1 else 0) + pulse x (step s) =
      pulse x s + 2 * (feeEast x s + feeEast (x+1) s) := by
  obtain ⟨b,p,d⟩ := s
  cases d <;> cases h : b p <;>
    simp [step, pulse, feeEast, turn, Direction.left, Direction.right, move,
      Direction.horizontal,h] <;> (repeat' split) <;> omega

theorem pulse_prefix (s : State) (x : Int) (T : Nat) :
    (columnTimes s x T).length + pulse x (run s T) =
      pulse x s + 2 * ((eastEntries x s T).length + (eastEntries (x+1) s T).length) := by
  have hcol (k : Nat) :
      (columnTimes s x (k+1)).length = (columnTimes s x k).length +
        if (run s k).pos.1 = x then 1 else 0 := by
    by_cases hp : (run s k).pos.1 = x <;> simp [columnTimes,List.range_succ,hp]
  have hent (y : Int) (k : Nat) :
      (eastEntries y s (k+1)).length = (eastEntries y s k).length + feeEast y (run s k) := by
    by_cases hp : (run s k).pos.1 < y ∧ y ≤ (step (run s k)).pos.1 <;>
      simp [eastEntries,List.range_succ,feeEast,hp]
  induction T with
  | zero => simp [columnTimes,eastEntries]
  | succ T ih =>
    rw [hcol,hent,hent,run_succ]
    have h := pulse_step x (run s T)
    omega

theorem fresh_column {s : State} {B x L : Int} {W : Nat}
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (h0 : s.pos.1 < L) (hw : ∀ p : Point, L ≤ p.1 → s.board p = false)
    (hx : L+W+1 ≤ x) (he : EscapesEast s) (n : Nat) :
    (columnTimes s x n).length ≤ coefficient W := by
  obtain ⟨N,hN⟩ := he x
  have hn : (columnTimes s x n).length ≤ (columnTimes s x (N+n)).length :=
    ((List.range_sublist.mpr (Nat.le_add_left _ _)).filter _).length_le
  have hp := pulse_prefix s x (N+n)
  have hi : pulse x s = 0 := by
    unfold pulse
    split <;> first | omega | (split <;> omega)
  have hf : pulse x (run s (N+n)) = 2 := ite_eq_left (hN _ (by omega))
  rw [hi,hf] at hp
  have h1 := fresh_entries hs h0 hw hx (N+n)
  have h2 := fresh_entries (X := x+1) hs h0 hw (by omega) (N+n)
  unfold coefficient
  omega

theorem east_period {s : State} {B : Int} {W T P : Nat} {m : Int}
    (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (he : EscapesEast s) (hm : 0 < m) (hh : HighwayFrom s T P (m,-m)) :
    P ≤ m.toNat * coefficient W := by
  obtain ⟨L,h0,hw⟩ := fresh_east_cut hf
  obtain ⟨S,hS⟩ := he (L+W)
  apply period_le_of_column_visits (s := run s S) (T := T) hm
  · intro x n
    by_cases hx : L+W+1 ≤ x
    · have hsub : columnTimes (run s S) x n ⊆ (columnTimes s x (S+n)).map (· - S) := by
        intro j hj
        obtain ⟨hjn,hj'⟩ := mem_columnTimes.mp hj
        rw [← run_add] at hj'
        exact List.mem_map.mpr ⟨S+j,mem_columnTimes.mpr ⟨by omega,hj'⟩,by omega⟩
      have hn : (columnTimes (run s S) x n).Nodup := List.filter_sublist.nodup List.nodup_range
      have hle := hn.length_le_of_subset hsub
      rw [List.length_map] at hle
      exact Nat.le_trans hle (fresh_column hs h0 hw hx he (S+n))
    · have hz : columnTimes (run s S) x n = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro t ht
        have ht' := (mem_columnTimes.mp ht).2
        rw [← run_add] at ht'
        have := hS (S+t) (by omega)
        omega
      rw [hz,List.length_nil]
      exact Nat.zero_le _
  · intro t ht
    rw [← run_add,← run_add,← Nat.add_assoc]
    exact congrArg Prod.fst (hh (S+t) (by omega)).1

theorem entryCap_ten : entryCap 10 = 35 := by decide +kernel
theorem coefficient_ten : coefficient 10 = 138 := by decide +kernel

#print axioms fresh_entries
#print axioms pulse_prefix
#print axioms fresh_column
#print axioms east_period
#print axioms coefficient_ten
end LangtonsAnt.DiagonalStrip.Fresh
