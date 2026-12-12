import DiagonalStripVisits

/-!
An east renewal sweeps the board in a strict order. At maximal weight
every internal turn is an upper corner. The required read colour there
is fixed by axis parity; after one flip no such site can be used again.
The order only inspects the prescribed region, so arbitrary changes on
its complement do not affect the comparison.
-/
namespace LangtonsAnt.DiagonalStrip

/-- Board bits at greater weight have priority. At equal weight, smaller
x is more significant. At a vertical site we prefer white, at a horizontal
site black. An unchanged more significant digit is allowed. -/
def Priority (p q : Point) : Prop :=
  weight p < weight q ∨ (weight p = weight q ∧ q.1 ≤ p.1)

def Sweep (a : Int) (R : Point → Prop) (b c : Board) : Prop :=
  ∃ p, R p ∧ b p ≠ c p ∧
    ∀ q, R q → Priority p q → b q ≠ c q → c q = !decide (weight q % 2 = a)

theorem Sweep.irrefl {a : Int} {R : Point → Prop} {b : Board} : ¬ Sweep a R b b := by
  rintro ⟨_,_,h,_⟩
  exact h rfl

theorem Sweep.congr {a : Int} {R : Point → Prop} {b c b' c' : Board}
    (h : Sweep a R b c) (hb : ∀ p, R p → b' p = b p) (hc : ∀ p, R p → c' p = c p) :
    Sweep a R b' c' := by
  obtain ⟨p,hp,hd,h⟩ := h
  refine ⟨p,hp,by rwa [hb p hp,hc p hp],?_⟩
  intro q hq
  rw [hb q hq,hc q hq]
  exact h q hq

theorem Sweep.trans {a : Int} {R : Point → Prop} {b c d : Board}
    (h₁ : Sweep a R b c) (h₂ : Sweep a R c d) : Sweep a R b d := by
  obtain ⟨p,hp,hpc,h⟩ := h₁
  obtain ⟨q,hq,hqd,g⟩ := h₂
  have no_double (r : Point) (hr : R r) (h₁ : Priority p r) (h₂ : Priority q r)
      (hbc : b r ≠ c r) (hcd : c r ≠ d r) : False :=
    hcd ((h r hr h₁ hbc).trans (g r hr h₂ hcd).symm)
  have link (r : Point) (hr : R r) (h₁ : Priority p r) (h₂ : Priority q r)
      (hd : b r ≠ d r) : Sweep a R b d := by
    refine ⟨r,hr,hd,?_⟩
    intro z hz hz' hbd
    unfold Priority at h₁ h₂ hz'
    by_cases he : c z = d z
    · rw [← he] at hbd ⊢
      exact h z hz (by unfold Priority; omega) hbd
    · exact g z hz (by unfold Priority; omega) he
  by_cases hq' : Priority p q
  · have hq₀ : Priority q q := by unfold Priority; omega
    apply link q hq hq' hq₀
    intro he
    exact no_double q hq hq' hq₀ (he ▸ Ne.symm hqd) hqd
  · have hp' : Priority q p := by unfold Priority at *; omega
    have hp₀ : Priority p p := by unfold Priority; omega
    apply link p hp hp₀ hp'
    intro he
    exact no_double p hp hp₀ hp' hpc (he ▸ Ne.symm hpc)

private theorem peak (f : Nat → Int) (N : Nat) (hn : 0 < N) :
    ∃ j, j < N ∧ ∀ i, i < N → f i ≤ f j := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · exact ⟨0,by omega,fun i hi => by rw [show i=0 by omega]; omega⟩
    obtain ⟨j,hj,h⟩ := ih (by omega)
    by_cases he : f j ≤ f n
    · refine ⟨n,by omega,?_⟩
      intro i hi
      by_cases hi' : i = n
      · rw [hi']; omega
      · have := h i (by omega); omega
    · refine ⟨j,by omega,?_⟩
      intro i hi
      by_cases hi' : i = n
      · rw [hi']; omega
      · exact h i (by omega)

private def rising : Direction → Bool
  | .north | .east => true
  | .south | .west => false

private theorem rises_iff (s : State) (i : Nat) :
    rising (run s (i+1)).dir = true ↔ weight (run s i).pos < weight (run s (i+1)).pos := by
  have h : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
  rw [h]
  cases (run s (i+1)).dir <;> simp [move,rising,weight] <;> omega

private theorem peak_color {s : State} {N i : Nat}
    (h₀ : rising s.dir = true) (hN : rising (run s N).dir = false)
    (hi : i < N) (ht : ∀ j, j < N → weight (run s j).pos ≤ weight (run s i).pos) :
    (run s i).board (run s i).pos = upperColor s (run s i).pos := by
  have hi' : rising (run s i).dir = true := by
    cases i with
    | zero => exact h₀
    | succ i =>
      have h := ht i (by omega)
      have he : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
      rw [he] at h
      cases hd : (run s (i+1)).dir <;> rw [hd] at h <;> simp [move,rising,weight] at h ⊢ <;> omega
  have hj : rising (run s (i+1)).dir = false := by
    by_cases he : i+1=N
    · rwa [he]
    cases hd : rising (run s (i+1)).dir
    · rfl
    · have := (rises_iff s i).1 hd
      have := ht (i+1) (by omega)
      omega
  have hc : upperColor s (run s i).pos = !(run s i).dir.horizontal := by
    unfold upperColor
    rw [←axisParity_run s i]
    unfold axisParity
    cases hd : (run s i).dir.horizontal <;> simp <;> omega
  rw [hc]
  change rising (turn ((run s i).board (run s i).pos) (run s i).dir) = false at hj
  cases hd : (run s i).dir <;> cases hb : (run s i).board (run s i).pos <;>
    simp [hd,hb,rising,turn,Direction.right,Direction.left,Direction.horizontal] at hi' hj ⊢

/-- A segment arrives from lower weight and its final step moves to lower
weight. Only the cells written during the segment must belong to R. -/
theorem upper_segment_sweep {s : State} {R : Point → Prop} {N : Nat}
    (h₀ : s.dir = .north ∨ s.dir = .east)
    (hN : (run s N).dir = .south ∨ (run s N).dir = .west)
    (hR : ∀ i, i < N → R (run s i).pos) :
    Sweep (axisParity s) R s.board (run s N).board := by
  have hn : 0 < N := by
    by_cases he : N = 0
    · subst N
      rw [run_zero] at hN
      rcases h₀ with h|h <;> rcases hN with g|g <;> rw [h] at g <;> contradiction
    · omega
  have hs : rising s.dir = true := by rcases h₀ with h|h <;> rw [h] <;> rfl
  have ht : rising (run s N).dir = false := by rcases hN with h|h <;> rw [h] <;> rfl
  obtain ⟨k,hk,hmax⟩ := peak (fun j => weight (run s j).pos) N hn
  let H := weight (run s k).pos
  have hq (q : Point) (hw : H ≤ weight q) (n : Nat) (h : n ≤ N) :
      (s.board q ≠ (run s n).board q → (run s n).board q = !upperColor s q) ∧
      ((∃ i, i < n ∧ (run s i).pos = q) → s.board q ≠ (run s n).board q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hu,hd⟩ := ih (by omega)
      have he : (run s (n+1)).board q = flip (run s n).board (run s n).pos q := rfl
      rw [he]
      by_cases hp : q = (run s n).pos
      · subst q
        have hc := peak_color hs ht (by omega : n < N) (fun j hj => Int.le_trans (hmax j hj) hw)
        have hi : s.board (run s n).pos = (run s n).board (run s n).pos := by
          by_cases hi : s.board (run s n).pos = (run s n).board (run s n).pos
          · exact hi
          have he' := hu hi
          rw [hc] at he'
          simp at he'
        rw [flip_same,hi,hc]
        cases upperColor s (run s n).pos <;> simp
      · rw [flip_other _ hp]
        refine ⟨hu,?_⟩
        rintro ⟨i,hi,hq'⟩
        have hne : i ≠ n := by intro hh; subst i; exact hp hq'.symm
        exact hd ⟨i,by omega,hq'⟩
  refine ⟨(run s k).pos,hR _ hk,(hq _ (Int.le_refl H) N (Nat.le_refl _)).2 ⟨k,hk,rfl⟩,?_⟩
  intro q _ hp hc
  have hhigh : H ≤ weight q := by unfold Priority at hp; dsimp [H]; omega
  exact (hq q hhigh N (Nat.le_refl _)).1 hc

/-- In particular, each east launch followed by its first west exit
strictly advances the restricted board, independently of launch height. -/
theorem east_return_sweep {s : State} {X : Int} {N : Nat}
    (he : s.dir = .east) (hw : (run s N).dir = .west)
    (hh : ∀ i, i < N → X ≤ (run s i).pos.1) :
    Sweep (axisParity s) (fun p => X ≤ p.1) s.board (run s N).board :=
  upper_segment_sweep (.inr he) (.inr hw) hh

/-- A finite chain can include arbitrary out-of-region board updates
between successive launches; it still cannot cycle on that region. -/
theorem sweep_chain {a : Int} {R : Point → Prop} {b : Nat → Board} {n : Nat}
    (hn : 0 < n) (h : ∀ i, i < n → Sweep a R (b i) (b (i+1))) :
    ∃ p, R p ∧ b 0 p ≠ b n p := by
  have hh : Sweep a R (b 0) (b n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases he : n=0
      · subst n; exact h 0 (by decide)
      · exact (ih (by omega) (fun i hi => h i (by omega))).trans (h n (by omega))
  obtain ⟨p,hp,he,_⟩ := hh
  exact ⟨p,hp,he⟩

#print axioms Sweep.trans
#print axioms upper_segment_sweep
#print axioms east_return_sweep
#print axioms sweep_chain

end LangtonsAnt.DiagonalStrip
