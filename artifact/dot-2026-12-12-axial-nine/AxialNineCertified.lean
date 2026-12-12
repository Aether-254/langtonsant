import AxialNineFinal

/-!
# Unconditional axial spread and periodic obstruction

All statements below apply the kernel-checked east-entry closure in
AxialNineFinal. A finite support assumption is used to locate fresh windows,
not to establish the local square law.
-/

namespace LangtonsAnt.AxialNine.Certified
open Generated

/-- A west-east crossing of an initially white rectangle of twelve columns and nine rows must
leave the nine rows at some time inside the eight columns before crossing. -/
theorem fresh_square {X B : Int} {s : State} {n : Nat}
    (hwest : s.pos.1 < X)
    (hwhite : ∀ p : Point, X ≤ p.1 → p.1 < X+12 → B ≤ p.2 → p.2 < B+9 →
      s.board p = false)
    (heast : X+12 ≤ (run s n).pos.1) :
    ∃ t, t < n ∧ X ≤ (run s t).pos.1 ∧ (run s t).pos.1 < X+12 ∧
      ((run s t).pos.2 < B ∨ B+9 ≤ (run s t).pos.2) :=
  square_excursion safe hwest hwhite heast

theorem fresh_slab_spread (s : State) (hf : FiniteSupport s.board) :
    ∃ A : Int, ∀ X : Int, A ≤ X → ∀ n, X+12 ≤ (run s n).pos.1 →
      ∃ i j, i < n ∧ j < n ∧ X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X+12 ∧
        X ≤ (run s j).pos.1 ∧ (run s j).pos.1 < X+12 ∧
        (run s i).pos.2 + 9 ≤ (run s j).pos.2 :=
  spread_of_crossing safe s hf

theorem escapes_nine_rows (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T ≤ n ∧ ((run s n).pos.2 < B ∨ B + 9 ≤ (run s n).pos.2) :=
  leaves_rows safe s hf B T

theorem escapes_nine_columns (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T ≤ n ∧ ((run s n).pos.1 < B ∨ B + 9 ≤ (run s n).pos.1) :=
  leaves_columns safe s hf B T

/-- The y-range in *every* single full period of a horizontally translating
trajectory spans at least nine units, i.e. it visits at least ten heights. -/
theorem horizontal_phase_spread {s : State} {P T : Nat} {a : Int}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P (a,0)) :
    ∃ i j, i < P ∧ j < P ∧
      (run s (T+i)).pos.2 + 9 ≤ (run s (T+j)).pos.2 := by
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
  obtain ⟨n,hn,he⟩ := escapes_nine_rows s hf B T
  obtain ⟨j,hj,hj'⟩ := hl n hn
  have : B ≤ (run s (T+j)).pos.2 := List.min_le_of_mem
    (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  change (run s (T+i)).pos.2 = B at hei
  exact ⟨i,j,List.mem_range.mp hi,hj,by omega⟩

#print axioms fresh_square
#print axioms fresh_slab_spread
#print axioms escapes_nine_rows
#print axioms escapes_nine_columns
#print axioms horizontal_phase_spread

end LangtonsAnt.AxialNine.Certified
