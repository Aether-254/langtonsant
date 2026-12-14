import CrossEscape

/-!
# Local fresh-slab and single-period consequences of width ten
-/

namespace LangtonsAnt.AxialTen.Certified
open Mouth.Pocket.Ten (exteriorCross cross_escape)

theorem fresh_slab_spread (s : State) (hf : FiniteSupport s.board) :
    ∃ A : Int, ∀ X : Int, A≤X → ∀ n, X+21≤(run s n).pos.1 →
      ∃ i j, i<n ∧ j<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+21 ∧
        X≤(run s j).pos.1 ∧ (run s j).pos.1<X+21 ∧
        (run s i).pos.2+10≤(run s j).pos.2 := by
  obtain ⟨cells,hs⟩ := hf
  let levels := s.pos.1 :: cells.map Prod.fst
  have hn : levels≠[] := by simp [levels]
  have hw : s.pos.1≤levels.max hn := List.le_max_of_mem (by simp [levels])
  refine ⟨levels.max hn + 1,?_⟩
  intro X hx n he
  have hz : ∀ p : Point, X≤p.1 → s.board p=false := by
    intro p hp
    cases hb : s.board p with
    | false => rfl
    | true =>
      have : p.1≤levels.max hn := List.le_max_of_mem
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hs _ hb,rfl⟩))
      omega
  have pick (B : Int) := fresh_square (B:=B) (X:=X) (by omega)
    (fun p hp _ _ _ => hz p hp) he
  let times := (List.range n).filter fun t =>
    decide (X≤(run s t).pos.1 ∧ (run s t).pos.1<X+21)
  let ys := times.map fun t => (run s t).pos.2
  have hm (t : Nat) : t∈times ↔ t<n ∧ X≤(run s t).pos.1 ∧
      (run s t).pos.1<X+21 := by simp [times]
  obtain ⟨t,ht,hl,hr,_⟩ := pick 0
  have hne : ys≠[] := List.ne_nil_of_mem (List.mem_map.mpr
    ⟨t,(hm t).mpr ⟨ht,hl,hr⟩,rfl⟩)
  obtain ⟨i,hi,hei⟩ := List.mem_map.mp (List.min_mem hne)
  obtain ⟨j,hj,hjl,hjr,hb⟩ := pick (ys.min hne)
  obtain ⟨hi,hil,hir⟩ := (hm i).mp hi
  have : ys.min hne≤(run s j).pos.2 := List.min_le_of_mem
    (List.mem_map.mpr ⟨j,(hm j).mpr ⟨hj,hjl,hjr⟩,rfl⟩)
  exact ⟨i,j,hi,hj,hil,hir,hjl,hjr,by omega⟩

theorem escapes_ten_rows (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T≤n ∧ ((run s n).pos.2<B ∨ B+10≤(run s n).pos.2) := by
  obtain ⟨_,h⟩ := cross_escape hf T
  obtain ⟨n,hn,_,hx⟩ := h 0 B
  exact ⟨n,hn,hx.2⟩

theorem escapes_ten_columns (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ n, T≤n ∧ ((run s n).pos.1<B ∨ B+10≤(run s n).pos.1) := by
  obtain ⟨_,h⟩ := cross_escape hf T
  obtain ⟨n,hn,_,hx⟩ := h B 0
  exact ⟨n,hn,hx.1⟩

theorem periodic_spread {P : Nat} {f : Nat → Int} (hp : 0<P)
    (he : ∀ B, ∃ n, f n<B ∨ B+10≤f n)
    (hperiod : ∀ n, f (n+P)=f n) :
    ∃ i j, i<P ∧ j<P ∧ f i+10≤f j := by
  have hmod : ∀ n, f (n%P)=f n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n<P
      · rw [Nat.mod_eq_of_lt hn]
      rw [Nat.mod_eq_sub_mod (by omega : n≥P),ih (n-P) (by omega)]
      exact (hperiod (n-P)).symm.trans (by rw [Nat.sub_add_cancel (by omega : P≤n)])
  let ys := (List.range P).map f
  have hne : ys≠[] := List.ne_nil_of_mem (List.mem_map.mpr
    ⟨0,List.mem_range.mpr hp,rfl⟩)
  obtain ⟨i,hi,hei⟩ := List.mem_map.mp (List.min_mem hne)
  obtain ⟨n,hn⟩ := he (ys.min hne)
  have hm := Nat.mod_lt n hp
  have : ys.min hne≤f (n%P) := List.min_le_of_mem
    (List.mem_map.mpr ⟨_,List.mem_range.mpr hm,rfl⟩)
  exact ⟨i,n%P,List.mem_range.mp hi,hm,by rw [hmod] at this ⊢;omega⟩

theorem horizontal_phase_spread {s : State} {P T : Nat} {a : Int}
    (hf : FiniteSupport s.board) (hP : 0<P) (hh : HighwayFrom s T P (a,0)) :
    ∃ i j, i<P ∧ j<P ∧ (run s (T+i)).pos.2+10≤(run s (T+j)).pos.2 := by
  apply periodic_spread (f:=fun t => (run s (T+t)).pos.2) hP
  · intro B
    obtain ⟨n,hn,he⟩ := escapes_ten_rows s hf B T
    exact ⟨n-T,by rw [show T+(n-T)=n by omega]; exact he⟩
  · intro t
    rw [←Nat.add_assoc,(hh (T+t) (by omega)).1]
    simp

theorem vertical_phase_spread {s : State} {P T : Nat} {a : Int}
    (hf : FiniteSupport s.board) (hP : 0<P) (hh : HighwayFrom s T P (0,a)) :
    ∃ i j, i<P ∧ j<P ∧ (run s (T+i)).pos.1+10≤(run s (T+j)).pos.1 := by
  apply periodic_spread (f:=fun t => (run s (T+t)).pos.1) hP
  · intro B
    obtain ⟨n,hn,he⟩ := escapes_ten_columns s hf B T
    exact ⟨n-T,by rw [show T+(n-T)=n by omega]; exact he⟩
  · intro t
    rw [←Nat.add_assoc,(hh (T+t) (by omega)).1]
    simp

end LangtonsAnt.AxialTen.Certified
