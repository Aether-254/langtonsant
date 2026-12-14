import PatchCloud

/-!
# Pigeonholing a fixed hot neighbor of a finite patch

The center must accumulate unbounded local time in the supplied family
of windows. There is no positive-frequency, recurrence or support
hypothesis. The tariff is monotone, even at jumps in the chosen scale.
-/

namespace LangtonsAnt.RangePower.Patch
noncomputable section

variable {s : State} {p q : Point} {A : List Point} {m i j : Nat}
  {F G : Nat → Nat → Prop}

theorem least_index (f : Nat → Nat) : ∃ k, ∀ j, f k ≤ f j := by
  suffices ∀ b, (∃ i, f i ≤ b) → ∃ k, ∀ j, f k ≤ f j from
    this (f 0) ⟨0,Nat.le_refl _⟩
  intro b
  induction b with
  | zero =>
    rintro ⟨i,hi⟩
    exact ⟨i,fun j => Nat.le_trans hi (Nat.zero_le _)⟩
  | succ b ih =>
    rintro ⟨i,hi⟩
    by_cases h : ∃ j, f j ≤ b
    · exact ih h
    · exact ⟨i,fun j => Nat.le_trans hi (Nat.lt_of_not_ge (fun hj => h ⟨j,hj⟩))⟩

private def opt (m : Nat) := Classical.choose (least_index (fee m))

/-- Best fee over the whole one-parameter family, for a patch of size m. -/
def toll (m : Nat) := fee m (opt m)

theorem toll_pos (m : Nat) : 0 < toll m := fee_pos _ _

theorem toll_le (m k : Nat) : toll m ≤ fee m k :=
  Classical.choose_spec (least_index (fee m)) k

theorem toll_price (m : Nat) : toll m ≤ price m := toll_le m (scale m)

theorem toll_mono (h : i ≤ j) : toll i ≤ toll j :=
  Nat.le_trans (toll_le i (opt j)) (fee_mono h _)

theorem toll_rate (r : Nat) : ∃ N : Nat, ∀ m ≥ N, toll m ^ r ≤ 2^m := by
  obtain ⟨N,hN⟩ := subexponential r
  exact ⟨N,fun m hm => Nat.le_trans (Nat.pow_le_pow_left (toll_price _) _) (hN _ hm)⟩

theorem rim_toll {n : Nat} (hp : p∈A) (h : toll A.length < visits s n p) :
    ∃ q, Rim A q ∧ visits s n p ≤ toll A.length * visits s n q :=
  spill (k:=opt A.length) hp h

/-- The number of visits to p is unbounded on the family F. -/
def Unbounded (F : Nat → Nat → Prop) (s : State) (p : Point) : Prop :=
  ∀ M : Nat, ∃ T n, F T n ∧ M < visits (run s T) n p

theorem Unbounded.weaken (h : Unbounded F s p) (he : ∀ T n, F T n → G T n) :
    Unbounded G s p := by
  intro M
  obtain ⟨T,n,hf,hv⟩ := h M
  exact ⟨T,n,he T n hf,hv⟩

theorem visits_le_length (s : State) (n : Nat) (p : Point) : visits s n p ≤ n := by
  unfold visits DiagonalStrip.visitTimes
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

private def neighbors (p : Point) : List Point :=
  [(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)]

private theorem nearby (h : Rim A q) : q ∈ A.flatMap neighbors := by
  obtain ⟨r,hr,ha⟩ := h.2
  refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
  simp [neighbors,Prod.ext_iff]
  unfold Adj at ha
  omega

private theorem pick_one (qs : List Point) (P : Point → Nat → Nat → Prop)
    (h : ∀ M : Nat, ∃ q ∈ qs, ∃ T n, P q T n ∧ M < visits (run s T) n p) :
    ∃ q ∈ qs, Unbounded (P q) s p := by
  induction qs with
  | nil =>
    obtain ⟨q,hq,_⟩ := h 0
    contradiction
  | cons a qs ih =>
    by_cases ha : Unbounded (P a) s p
    · exact ⟨a,List.mem_cons_self,ha⟩
    simp only [Unbounded,Classical.not_forall,not_exists,not_and] at ha
    obtain ⟨B,hB⟩ := ha
    obtain ⟨q,hq,he⟩ := ih (by
      intro M
      obtain ⟨q,hq,T,n,hf,hv⟩ := h (B+M)
      rcases List.mem_cons.mp hq with rfl | hd
      · exact False.elim (hB T n hf (by omega))
      · exact ⟨q,hd,T,n,hf,by omega⟩)
    exact ⟨q,List.mem_cons_of_mem _ hq,he⟩

theorem Unbounded.extend (h : Unbounded F s p) (hp : p∈A) :
    ∃ q, Rim A q ∧ Unbounded (fun T n =>
      F T n ∧ visits (run s T) n p ≤ toll A.length * visits (run s T) n q) s p := by
  obtain ⟨q,_,hh⟩ := pick_one (s:=s) (p:=p) (A.flatMap neighbors)
    (fun q T n => Rim A q ∧ F T n ∧
      visits (run s T) n p ≤ toll A.length * visits (run s T) n q) (by
    intro M
    obtain ⟨T,n,hf,hv⟩ := h (toll A.length + M)
    obtain ⟨q,hq,he⟩ := rim_toll hp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv)
    exact ⟨q,nearby hq,T,n,⟨hq,hf,he⟩,by omega⟩)
  obtain ⟨_,_,⟨hq,_⟩,_⟩ := hh 0
  exact ⟨q,hq,hh.weaken (fun _ _ hh => hh.2)⟩

end
end LangtonsAnt.RangePower.Patch
