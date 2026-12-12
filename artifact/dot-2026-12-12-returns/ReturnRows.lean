import ReturnRectangles

/-!
# Genuine recurrence versus one-sided escape in horizontal strips

Finite but arbitrarily high visit counts need not witness recurrence.
Here recurrence always means that the *same* site is reached arbitrarily
late. If even the set of recurrent sites alone is bounded above, its
highest row and the one below are fully recurrent. An eventually strip-
confined trajectory therefore obeys a sharp trichotomy.
-/
namespace LangtonsAnt.Returns

variable {s : State}

theorem collar {p q : Point} (hp : Quiet s p) (hg : gap p q ≤ 2)
    (hn : ¬ Component (Quiet s) p q) : Often s q :=
  Classical.byContradiction (fun hq => by have := quiet_separation hp hq hn;omega)

def Highest (s : State) (y : Int) : Prop :=
  (∃ x, Often s (x,y)) ∧ ∀ p, Often s p → p.2 ≤ y

theorem highest_exists {Y : Int} (h : ∃ p, Often s p)
    (hb : ∀ p, Often s p → p.2 ≤ Y) : ∃ y, Highest s y := by
  obtain ⟨p,hp⟩ := h
  have hmax (k : Nat) (hup : ∀ q, Often s q → q.2 ≤ p.2+k) :
      ∃ y, Highest s y := by
    induction k with
    | zero =>
      exact ⟨p.2,⟨p.1,hp⟩,fun q hq => by have := hup q hq;omega⟩
    | succ k ih =>
      by_cases he : ∃ x, Often s (x,p.2+↑(k+1))
      · exact ⟨p.2+↑(k+1),he,hup⟩
      · apply ih
        intro q hq
        have := hup q hq
        by_cases h' : q.2 = p.2+↑(k+1)
        · exact (he ⟨q.1,by rw [← h'];exact hq⟩).elim
        · omega
  exact hmax (Y-p.2).toNat (fun q hq => by have := hb q hq;omega)

theorem Highest.pair {y : Int} (h : Highest s y) (x : Int) :
    Often s (x,y) ∧ Often s (x,y-1) := by
  obtain ⟨⟨x₀,h₀⟩,hm⟩ := h
  have hq (t : Int) : Quiet s (t,y+1) := by
    intro hr
    have := hm _ hr
    simp only at this
    omega
  have hh : Often s (x,y) := by
    apply Classical.byContradiction
    intro hn
    have hv := (quiet_closed s).swap.copy (x := y+1) (x' := y) (a := x) (b := x₀)
      (by omega) (fun t _ => hq t) hn x₀ (by unfold Between;omega)
    exact hv h₀
  refine ⟨hh,Classical.byContradiction (fun hn => ?_)⟩
  exact quiet_closed s (p := (x,y)) (a := (x,y+1)) (b := (x,y-1))
    (by simp;omega) (by simp only [gap];omega) (by simp only [gap];omega) (hq x) hn hh

theorem recurrent_rows {Y : Int} (h : ∃ p, Often s p)
    (hb : ∀ p, Often s p → p.2 ≤ Y) :
    ∃ y, Highest s y ∧ ∀ x : Int, Often s (x,y) ∧ Often s (x,y-1) := by
  obtain ⟨y,hy⟩ := highest_exists h hb
  exact ⟨y,hy,hy.pair⟩

/-- Permanent departure from every finite box. -/
def Transient (s : State) : Prop :=
  ∀ R : Nat, ∃ T : Nat, ∀ n ≥ T, R < (run s n).pos.1.natAbs ∨ R < (run s n).pos.2.natAbs

theorem transient_iff : Transient s ↔ ∀ p, Quiet s p := by
  constructor
  · intro ht p hp
    obtain ⟨T,hT⟩ := ht (p.1.natAbs+p.2.natAbs)
    obtain ⟨n,hn,hp'⟩ := hp T
    have hh := hT n hn
    change (run s n).pos = p at hp'
    rw [hp'] at hh
    omega
  · intro h R
    let coords := (List.range (2*R+1)).map fun j : Nat => (j:Int)-R
    have hc (x : Int) (hx : x.natAbs ≤ R) : x ∈ coords := by
      exact List.mem_map.mpr ⟨(x+R).toNat,List.mem_range.mpr (by omega),by omega⟩
    let cells := coords.flatMap fun x => coords.map fun y => (x,y)
    obtain ⟨T,hT⟩ := recurrent_tail (fun n => (run s n).pos) cells
    refine ⟨T,fun n hn => ?_⟩
    by_cases hx : R < (run s n).pos.1.natAbs
    · exact Or.inl hx
    by_cases hy : R < (run s n).pos.2.natAbs
    · exact Or.inr hy
    exact (h _ (hT n hn (List.mem_flatMap.mpr
      ⟨_,hc _ (Nat.le_of_not_lt hx),List.mem_map.mpr ⟨_,hc _ (Nat.le_of_not_lt hy),rfl⟩⟩))).elim

def Strip (s : State) : Prop :=
  ∃ H T : Nat, ∀ n ≥ T, (run s n).pos.2.natAbs ≤ H

def Eastward (s : State) : Prop :=
  ∀ X : Int, ∃ T : Nat, ∀ n ≥ T, X < (run s n).pos.1

def Westward (s : State) : Prop :=
  ∀ X : Int, ∃ T : Nat, ∀ n ≥ T, (run s n).pos.1 < X

theorem Strip.recurrent_bound (hs : Strip s) :
    ∃ Y : Int, ∀ p, Often s p → p.2 ≤ Y := by
  obtain ⟨H,T,hT⟩ := hs
  refine ⟨H,fun p hp => ?_⟩
  obtain ⟨n,hn,hp'⟩ := hp T
  have := hT n hn
  change (run s n).pos = p at hp'
  rw [hp'] at this
  omega

private theorem step_x (s : State) (i : Nat) :
    (run s i).pos.1-1 ≤ (run s (i+1)).pos.1 ∧ (run s (i+1)).pos.1 ≤ (run s i).pos.1+1 := by
  change _ ≤ (move (run s i).pos (run s (i+1)).dir).1 ∧
    (move (run s i).pos (run s (i+1)).dir).1 ≤ _
  cases (run s (i+1)).dir <;> simp only [move] <;> omega

theorem Strip.escape (hs : Strip s) (ht : Transient s) : Eastward s ∨ Westward s := by
  obtain ⟨H,T,hT⟩ := hs
  have outside (R : Nat) : ∃ U, ∀ n ≥ U, R < (run s n).pos.1.natAbs := by
    obtain ⟨U,hU⟩ := ht (R+H)
    refine ⟨T+U,fun n hn => ?_⟩
    have := hU n (by omega)
    have := hT n (by omega)
    omega
  obtain ⟨K,hK⟩ := outside 0
  by_cases h : 0 < (run s K).pos.1
  · have hpos (n : Nat) (hn : K ≤ n) : 0 < (run s n).pos.1 := by
      induction hn with
      | refl => exact h
      | @step m hm ih =>
        have := hK (m+1) (Nat.le.step hm)
        have := step_x s m
        change 0 < (run s (m+1)).pos.1
        omega
    refine Or.inl (fun X => ?_)
    obtain ⟨U,hU⟩ := outside X.natAbs
    exact ⟨K+U,fun n hn => by have := hU n (by omega);have := hpos n (by omega);omega⟩
  · have hneg (n : Nat) (hn : K ≤ n) : (run s n).pos.1 < 0 := by
      induction hn with
      | refl => have := hK K (Nat.le_refl _);omega
      | @step m hm ih =>
        have := hK (m+1) (Nat.le.step hm)
        have := step_x s m
        change (run s (m+1)).pos.1 < 0
        omega
    refine Or.inr (fun X => ?_)
    obtain ⟨U,hU⟩ := outside X.natAbs
    exact ⟨K+U,fun n hn => by have := hU n (by omega);have := hneg n (by omega);omega⟩

theorem Strip.trichotomy (hs : Strip s) :
    Eastward s ∨ Westward s ∨
      ∃ y, Highest s y ∧ ∀ x : Int, Often s (x,y) ∧ Often s (x,y-1) := by
  by_cases hr : ∃ p, Often s p
  · obtain ⟨Y,hY⟩ := hs.recurrent_bound
    exact Or.inr (Or.inr (recurrent_rows hr hY))
  · have ht := transient_iff.mpr (fun p hp => hr ⟨p,hp⟩)
    exact (hs.escape ht).imp_right Or.inl

end LangtonsAnt.Returns
