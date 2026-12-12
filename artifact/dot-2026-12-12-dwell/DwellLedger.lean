import DwellCredit

/-!
# Spatial ledger, independent of any ordering of visited cells

The footprint of a finite segment contains no duplicates. For any
nonnegative static price on sites, signed revalued bend income equals
the exact change in the ledger. This permits one accounting step for
a *pair* of cuts and permits bounds by the total Hamming distance.
-/

namespace LangtonsAnt.S120.Dwell

def footprint (s : State) : Nat → List Point
  | 0 => []
  | n+1 =>
    let ps := footprint s n
    let p := (run s n).pos
    if p ∈ ps then ps else p :: ps

theorem footprint_nodup (s : State) (n : Nat) : (footprint s n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [footprint]
    split
    · exact ih
    · rename_i hn; exact List.nodup_cons.mpr ⟨hn, ih⟩

theorem mem_footprint (s : State) (n : Nat) (p : Point) :
    p ∈ footprint s n ↔ ∃ i < n, (run s i).pos = p := by
  induction n with
  | zero => simp [footprint]
  | succ n ih =>
    have he : p ∈ footprint s (n+1) ↔ (run s n).pos = p ∨ p ∈ footprint s n := by
      rw [footprint]
      split
      · rename_i hm
        exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hm) id⟩
      · simp [eq_comm]
    rw [he, ih]
    constructor
    · rintro (he | ⟨i, hi, hh⟩)
      · exact ⟨n, by omega, he⟩
      · exact ⟨i, by omega, hh⟩
    · rintro ⟨i, hi, he⟩
      by_cases hx : i = n
      · subst i; exact .inl he
      · exact .inr ⟨i, by omega, he⟩

def ledger (f : Point → Nat) (s : State) (ps : List Point) : Int :=
  (ps.map (fun p => (f p : Int) * credit s p)).sum

theorem ledger_step (t : Bool) (f : Point → Nat) (s : State) (ps : List Point)
    (hd : ps.Nodup) : ledger f s ps - ledger f (step s) ps =
      if s.pos ∈ ps then (f s.pos : Int) * gain t s else 0 := by
  induction ps with
  | nil => simp [ledger]
  | cons p ps ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have hp := credit_step t s p
    have he := ih hd
    have hl (a : State) : ledger f a (p::ps) = (f p : Int) * credit a p + ledger f a ps := by
      simp [ledger]
    rw [hl, hl]
    simp only [List.mem_cons]
    by_cases hx : s.pos = p
    · subst p
      rw [ite_eq_right hn] at he
      rw [ite_eq_left rfl] at hp
      rw [ite_eq_left (Or.inl rfl), ← hp, Int.mul_add]
      omega
    · rw [ite_eq_right hx, Int.zero_add] at hp
      rw [hp]
      simp only [hx, false_or]
      omega

theorem ledger_run (t : Bool) (f : Point → Nat) (s : State) (ps : List Point)
    (hd : ps.Nodup) (n : Nat) (hm : ∀ i, i < n → (run s i).pos ∈ ps) :
    Motif.total n (fun i => (f (run s i).pos : Int) * gain t (run s i)) =
      ledger f s ps - ledger f (run s n) ps := by
  induction n with
  | zero => simp [Motif.total]
  | succ n ih =>
    have hh := ledger_step t f (run s n) ps hd
    rw [ite_eq_left (hm n (by omega))] at hh
    rw [Motif.total, ih (fun i hi => hm i (by omega)), run_succ]
    omega

def paying (f : Point → Nat) (a b : State) (p : Point) : Bool :=
  decide (0 < f p ∧ credit b p < credit a p)

theorem ledger_bound (f : Point → Nat) (a b : State) (ps : List Point)
    (k : Nat) (hb : ∀ p ∈ ps, f p ≤ k) :
    ledger f a ps - ledger f b ps ≤ ↑((ps.filter (paying f a b)).length * k) := by
  induction ps with
  | nil => simp [ledger]
  | cons p ps ih =>
    have ha := hb p (by simp)
    have ht := ih (fun p hp => hb p (List.mem_cons_of_mem _ hp))
    have hl (s : State) : ledger f s (p::ps) = (f p : Int) * credit s p + ledger f s ps := by
      simp [ledger]
    rw [hl, hl, List.filter_cons]
    split
    · rename_i hp
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      unfold credit
      split <;> split <;> simp only [Int.mul_one, Int.mul_zero] <;> omega
    · rename_i hp
      simp only [paying, decide_eq_true_eq] at hp
      unfold credit at hp ⊢
      split at hp <;> split at hp <;> simp_all only [ite_true, ite_false, Int.mul_one, Int.mul_zero]
        <;> omega

theorem spatial_bound (t : Bool) (f : Point → Nat) (s : State) (n k : Nat)
    (hb : ∀ i, i < n → f (run s i).pos ≤ k)
    (cs : List Point) (hc : ∀ p, 0 < f p → gained s n p → p ∈ cs) :
    Motif.total n (fun i => (f (run s i).pos : Int) * gain t (run s i)) ≤ ↑(cs.length * k) := by
  have hd := footprint_nodup s n
  have hm (i : Nat) (hi : i < n) : (run s i).pos ∈ footprint s n :=
    (mem_footprint s n _).mpr ⟨i,hi,rfl⟩
  rw [ledger_run t f s _ hd n hm]
  have hx (p : Point) (hp : p ∈ footprint s n) : f p ≤ k := by
    obtain ⟨i, hi, rfl⟩ := (mem_footprint s n p).mp hp
    exact hb i hi
  refine Int.le_trans (ledger_bound f s _ _ k hx) (Int.ofNat_le.mpr (Nat.mul_le_mul_right k ?_))
  apply (List.filter_sublist.nodup hd).length_le_of_subset
  intro p hp
  have he : 0 < f p ∧ credit (run s n) p < credit s p :=
    of_decide_eq_true (List.mem_filter.mp hp).2
  exact hc p he.1 he.2

end LangtonsAnt.S120.Dwell
