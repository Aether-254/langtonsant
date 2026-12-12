import AxialEightMasks

/-!
# Unconditional axial spread and periodic obstruction

All statements below apply the kernel-checked east-entry closure in
AxialEightMasks. A finite support assumption is used to locate fresh windows,
not to establish the local square law.
-/

namespace LangtonsAnt.AxialWindow.Eight

/-- A west-east crossing of an initially white square of side eight must
leave the eight rows at some time inside the eight columns before crossing. -/
theorem fresh_square {X B : Int} {s : State} {n : Nat}
    (hwest : s.pos.1 < X)
    (hwhite : ∀ p : Point, X ≤ p.1 → p.1 < X+8 → B ≤ p.2 → p.2 < B+8 →
      s.board p = false)
    (heast : X+8 ≤ (run s n).pos.1) :
    ∃ t, t < n ∧ X ≤ (run s t).pos.1 ∧ (run s t).pos.1 < X+8 ∧
      ((run s t).pos.2 < B ∨ B+8 ≤ (run s t).pos.2) :=
  square_excursion safe hwest hwhite heast

theorem fresh_slab_spread (s : State) (hf : FiniteSupport s.board) :
    ∃ A : Int, ∀ X : Int, A ≤ X → ∀ n, X+8 ≤ (run s n).pos.1 →
      ∃ i j, i < n ∧ j < n ∧ X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X+8 ∧
        X ≤ (run s j).pos.1 ∧ (run s j).pos.1 < X+8 ∧
        (run s i).pos.2 + 8 ≤ (run s j).pos.2 :=
  spread_of_crossing safe s hf

theorem escapes_eight_rows (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T ≤ n ∧ ((run s n).pos.2 < B ∨ B + 8 ≤ (run s n).pos.2) :=
  leaves_rows safe s hf B T

theorem escapes_eight_columns (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T ≤ n ∧ ((run s n).pos.1 < B ∨ B + 8 ≤ (run s n).pos.1) :=
  leaves_columns safe s hf B T

/-- The y-range in *every* single full period of a horizontally translating
trajectory spans at least eight units, i.e. it visits at least nine heights. -/
theorem horizontal_phase_spread {s : State} {P T : Nat} {a : Int}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P (a,0)) :
    ∃ i j, i < P ∧ j < P ∧
      (run s (T+i)).pos.2 + 8 ≤ (run s (T+j)).pos.2 := by
  let ys := (List.range P).map (fun i => (run s (T+i)).pos.2)
  have hne : ys ≠ [] := List.ne_nil_of_mem
    (List.mem_map.mpr ⟨0,List.mem_range.mpr hP,rfl⟩)
  let B := ys.min hne
  obtain ⟨i,hi,hei⟩ := List.mem_map.mp (List.min_mem hne)
  have hl : ∀ t, T ≤ t → ∃ j, j < P ∧ (run s t).pos.2 = (run s (T+j)).pos.2 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      by_cases he : t < T+P
      · exact ⟨t-T,by omega,by rw [show T+(t-T) = t by omega]⟩
      obtain ⟨j,hj,hx⟩ := ih (t-P) (by omega) (by omega)
      have h := congrArg Prod.snd (hh (t-P) (by omega)).1
      rw [show t-P+P = t by omega] at h
      simp only [Int.add_zero] at h
      exact ⟨j,hj,h.trans hx⟩
  obtain ⟨n,hn,he⟩ := escapes_eight_rows s hf B T
  obtain ⟨j,hj,hj'⟩ := hl n hn
  have : B ≤ (run s (T+j)).pos.2 := List.min_le_of_mem
    (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  change (run s (T+i)).pos.2 = B at hei
  exact ⟨i,j,List.mem_range.mp hi,hj,by omega⟩

private def hAxis (s : State) : Int := if s.dir.horizontal then 1 else 0

private theorem vertical_displacement (s : State) (i j : Nat) (hij : i ≤ j) :
    2*((run s j).pos.2 - (run s i).pos.2) ≤
        (j:Int)-i + hAxis (run s i) - hAxis (run s j) ∧
    2*((run s i).pos.2 - (run s j).pos.2) ≤
        (j:Int)-i + hAxis (run s i) - hAxis (run s j) := by
  have one (q : State) :
      2*((step q).pos.2 - q.pos.2) ≤ 1 + hAxis q - hAxis (step q) ∧
      2*(q.pos.2 - (step q).pos.2) ≤ 1 + hAxis q - hAxis (step q) := by
    cases hq : q.dir <;> cases hb : q.board q.pos <;>
      simp [step,hAxis,turn,Direction.right,Direction.left,Direction.horizontal,move,hq,hb] <;>
      omega
  induction j with
  | zero => rw [show i = 0 by omega]; omega
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]; omega
    have hi := ih (by omega)
    have hm := one (run s j)
    rw [run_succ]
    omega

/-- A full period must pay for both vertical sweeps. The horizontal-axis
correction cancels at the join, avoiding a two-step rounding loss. -/
theorem horizontal_period_ge_32 {s : State} {P T : Nat} {a : Int}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P (a,0)) :
    32 ≤ P := by
  obtain ⟨i,j,hi,hj,h⟩ := horizontal_phase_spread hf hP hh
  have cycle (n : Nat) :
      (run s (T+n+P)).pos.2 = (run s (T+n)).pos.2 ∧
      hAxis (run s (T+n+P)) = hAxis (run s (T+n)) := by
    obtain ⟨hp,hd⟩ := hh (T+n) (by omega)
    unfold hAxis
    rw [hp,hd]
    simp
  rcases Nat.le_total i j with he | he
  · have ha := vertical_displacement s (T+i) (T+j) (by omega)
    have hb := vertical_displacement s (T+j) (T+i+P) (by omega)
    obtain ⟨hc,hd⟩ := cycle i
    omega
  · have ha := vertical_displacement s (T+j) (T+i) (by omega)
    have hb := vertical_displacement s (T+i) (T+j+P) (by omega)
    obtain ⟨hc,hd⟩ := cycle j
    omega

theorem vertical_period_ge_32 {s : State} {P T : Nat} {a : Int}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P (0,a)) :
    32 ≤ P :=
  horizontal_period_ge_32 (a := a) (finiteSupport_rotate hf .east) hP (hh.rotate .east)

end LangtonsAnt.AxialWindow.Eight
