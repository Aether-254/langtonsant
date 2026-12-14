import FoldMass

/-!
# Choosing a low-traffic residue

The total number of east arrivals in a whole drift-width panel is
known exactly. One of its columns therefore has at most the average
number of east arrivals, even if the horizon is later than the tape.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay DiagonalStrip

variable {s : State} {T P e n m : Nat} {v : Point} {X Y : Int}

private theorem minimizer (f : Nat → Nat) (hm : 0<m) :
    ∃ i, i<m ∧ ∀ j, j<m → f i ≤ f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m=0
    · refine ⟨0,hm,?_⟩
      intro j hj
      rw [show j=0 by omega];exact Nat.le_refl _
    obtain ⟨i,hi,hmin⟩ := ih (by omega)
    rcases Nat.le_total (f m) (f i) with h|h
    · refine ⟨m,Nat.lt_succ_self m,?_⟩
      intro j hj
      by_cases he : j=m
      · rw [he];exact Nat.le_refl _
      exact Nat.le_trans h (hmin j (by omega))
    · refine ⟨i,by omega,?_⟩
      intro j hj
      by_cases he : j=m
      · rwa [he]
      exact hmin j (by omega)

private theorem ledger_min {a : Nat}
    (h : ∀ j : Nat, j<m → a≤eastCount s n (X+j)) :
    m*a ≤ ledger s X n m := by
  induction m with
  | zero => simp [ledger]
  | succ m ih =>
    rw [Nat.succ_mul,ledger]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h m (by omega))

theorem Panel.count_bound (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hy : Y<X+v.1) (N : Nat) : eastCount s N Y ≤ eastCount s (e+1+P) Y := by
  rcases Nat.le_total N (e+1+P) with h₀|h₀
  · obtain ⟨l,he⟩ := entries_tail (s:=s) (X:=Y) h₀
    rw [eastCount,eastCount,he,List.length_append]
    omega
  have he : T≤e := Nat.le_of_not_lt (fun ht =>
    Int.not_le_of_gt (h.far (e+1) (by omega)) hl.1.2)
  have h₁ := last_crossing_shift h.shift he hl
  have hu : ∀ j, e+1+P≤j → j<N → ¬Crossing Y s j := by
    intro j hj _ hc
    exact hc.1 (Int.le_trans (Int.le_of_lt hy) (h₁.2 j (by omega)))
  rw [eastCount,eastCount,entries_flat h₀ hu]
  exact Nat.le_refl _

/-- The selected residue works for every horizon simultaneously. -/
theorem Panel.choose (h : Panel s T P v X) :
    ∃ Y, X≤Y ∧ Y<X+v.1 ∧ Panel s T P v Y ∧
      ∀ N, 4*(v.1.toNat*eastCount s N Y) ≤ P+2*v.1.toNat := by
  obtain ⟨e,hl⟩ := h.last
  have hm := h.advance
  obtain ⟨i,hi,hmin⟩ := minimizer
    (fun j => eastCount s (e+1+P) (X+j)) (show 0<v.1.toNat by omega)
  have hy : X+i<X+v.1 := by omega
  refine ⟨X+i,by omega,hy,⟨h.shift,hm,h.period,?_⟩,?_⟩
  · intro j hj
    have := h.far j hj
    omega
  · intro N
    rw [←h.ledger_mass hl]
    exact Nat.mul_le_mul_left 4 (Nat.le_trans
      (Nat.mul_le_mul_left _ (h.count_bound hl hy N)) (ledger_min hmin))

private theorem finite_bound (l : List Point) :
    ∃ R : Int, ∀ p, p∈l → p.1<R := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨R,hr⟩ := ih
    refine ⟨max R (a.1+1),?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · omega
    have := hr p hp
    omega

theorem far_panel (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hm : 0<v.1) :
    ∃ X, Panel s T P v X ∧ ∀ p : Point, X≤p.1 → s.board p=false := by
  have hp : 0<P := by
    by_cases hz : P=0
    · have hh := congrArg Prod.fst (h T (Nat.le_refl T)).1
      change (run s (T+P)).pos.1=(run s T).pos.1+v.1 at hh
      rw [hz,Nat.add_zero] at hh
      omega
    omega
  obtain ⟨l,hl⟩ := hf
  obtain ⟨R,hR⟩ := finite_bound l
  refine ⟨max R (s.pos.1+(T:Int)+P+1),⟨h,hm,hp,?_⟩,?_⟩
  · intro j hj
    have := x_le_xstart_add_time s j
    omega
  · intro p hp
    cases hb : s.board p with
    | false => rfl
    | true =>
      have := hR p (hl p hb)
      omega

#print axioms Panel.count_bound
#print axioms Panel.choose
#print axioms far_panel

end LangtonsAnt.FreshPieces.Fold
