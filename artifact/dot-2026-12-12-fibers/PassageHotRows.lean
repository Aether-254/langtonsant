import PassageThinSlabs
import PassageEntropy
import AxialEscape

/-!
# Forced high-visit row pairs

If a bounded-height block has no pair of adjacent horizontal rows
visited more than K times at *every* column, all local visit counts
are bounded in terms of the block dimensions and K. This is purely
local and does not use finite support. Combining with cut entropy bounds
the number of exceptional columns on a nonperiodic orbit.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip AxialCurrent

variable {s : State} {A B X Y : Int} {D H N K : Nat}

/-- All observations in the selected block are in H consecutive rows. -/
def Flat (s : State) (A B Y : Int) (H N : Nat) : Prop :=
  ∀ j < N, A ≤ (run s j).pos.1 → (run s j).pos.1 < B →
    Y ≤ (run s j).pos.2 ∧ (run s j).pos.2 < Y+H

/-- A full two-row rectangle of high local time. No order of visits is
specified, nor is the ant assumed to stay inside the rectangle. -/
def HotPair (s : State) (A B : Int) (K N : Nat) : Prop :=
  ∃ y : Int, ∀ x : Int, A ≤ x → x < B →
    K < (visitTimes s (x,y) N).length ∧ K < (visitTimes s (x,y-1) N).length

theorem vertical_charge (s : State) (x y : Int) (N : Nat) :
    (visitTimes s (x,y) N).length ≤ (visitTimes s (x,y+1) N).length +
      (visitTimes s (x,y-1) N).length + 4 := by
  have h₁ := (port_axes s (x,y) N).2
  have h₂ := (port_axes s (x,y+1) N).2
  have h₃ := (port_axes s (x,y-1) N).2
  have h₄ := port_adjacent s (x,y) .north N
  have h₅ := port_adjacent s (x,y) .south N
  simp only [move,opp] at h₄ h₅
  omega

/-- An upper bound on the row above and a single known low-visit cell
control the whole row. For cells on its right we rotate by a quarter turn. -/
theorem row_propagation (hw : B ≤ A+D)
    (hu : ∀ x : Int, A ≤ x → x < B → (visitTimes s (x,Y+1) N).length ≤ K)
    (hc : ∃ q : Int, A ≤ q ∧ q < B ∧ (visitTimes s (q,Y) N).length ≤ K)
    (x : Int) (ha : A ≤ x) (hb : x < B) :
    (visitTimes s (x,Y) N).length ≤ 2*((K+4)*3^(D+1)) := by
  obtain ⟨q,hqa,hqb,hq⟩ := hc
  have aux {r : State} {p : Point} {d w : Nat} (h : Walls r N p d w K)
      (he : d+w ≤ D+1) :
      (visitTimes r p N).length ≤ 2*((K+4)*3^(D+1)) := by
    have hv := h.geometric.2.2
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (K+4)
      (Nat.pow_le_pow_right (show 0 < 3 by decide) he))
    omega
  by_cases h : x ≤ q
  · apply aux (d:=(q-x).toNat) (w:=1) _ (by omega)
    constructor
    · rintro ⟨a,b⟩ he hl hr
      simp only at he hl hr
      have heq : a = q := by omega
      rw [heq]
      rcases show b = Y ∨ b = Y+1 by omega with rfl | rfl
      · exact hq
      · exact hu q hqa hqb
    · rintro ⟨a,b⟩ he hl hr
      simp only at he hl hr
      rw [show b = Y+1 by omega]
      exact hu a (by omega) (by omega)
  · rw [← visit_rotate s .east]
    apply aux (d:=1) (w:=(x-q).toNat) _ (by omega)
    constructor
    · rintro ⟨a,b⟩ he hl hr
      simp only [rotatePoint] at he hl hr
      rw [show (a,b) = rotatePoint .east (-b,Y+1) by
        simp [rotatePoint];omega,visit_rotate]
      exact hu (-b) (by omega) (by omega)
    · rintro ⟨a,b⟩ he hl hr
      simp only [rotatePoint] at he hl hr
      rw [show (a,b) = rotatePoint .east (q,a) by
        simp [rotatePoint];omega,visit_rotate]
      rcases show a = Y ∨ a = Y+1 by omega with rfl | rfl
      · exact hq
      · exact hu q hqa hqb

def pairCost (D K : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => 2*((pairCost D K h + K + 8)*3^(D+1))

theorem no_pair_local (hw : B ≤ A+D) (hc : ¬HotPair s A B K N)
    (hu : ∀ j < N, A ≤ (run s j).pos.1 → (run s j).pos.1 < B →
      (run s j).pos.2 < Y+H)
    (x : Int) (ha : A ≤ x) (hb : x < B) :
    (visitTimes s (x,Y) N).length ≤ pairCost D K H := by
  induction H generalizing Y x with
  | zero =>
    apply Nat.le_of_eq
    apply no_visits
    intro j hj he
    have h := hu j hj
    rw [he] at h
    have := h ha hb
    simp at this
  | succ h ih =>
    let U := pairCost D K h
    have above (q : Int) (hqa : A ≤ q) (hqb : q < B) :
        (visitTimes s (q,Y+1) N).length ≤ U := by
      apply ih _ q hqa hqb
      intro j hj h₁ h₂
      have := hu j hj h₁ h₂
      omega
    have cold : ∃ q : Int, A ≤ q ∧ q < B ∧
        (visitTimes s (q,Y) N).length ≤ U+K+4 := by
      apply Classical.byContradiction
      intro hnil
      apply hc
      refine ⟨Y,?_⟩
      intro q hqa hqb
      have hgt : U+K+4 < (visitTimes s (q,Y) N).length :=
        Nat.lt_of_not_ge (fun hle => hnil ⟨q,hqa,hqb,hle⟩)
      have := vertical_charge s q Y N
      have := above q hqa hqb
      omega
    have hbound := row_propagation hw (fun q hq hq' =>
      Nat.le_trans (above q hq hq') (show U ≤ U+K+4 by omega)) cold x ha hb
    rw [pairCost]
    change _ ≤ 2*((U+K+8)*3^(D+1))
    exact hbound

theorem Flat.narrow (hf : Flat s A B Y H N) (he : B ≤ (run s N).pos.1) :
    Narrow s A B H N := by
  intro X ha hb
  refine ⟨X+Y,?_⟩
  intro v hv
  obtain ⟨e,he',hc,rfl⟩ := stack_height_mem hv
  have hp := (crossing_pose hc).1
  have ht : e+1 < N := by
    by_cases hi : e+1 = N
    · rw [hi] at hp;rw [hp] at he; simp only at he;omega
    · omega
  have h := hf (e+1) ht
  rw [hp] at h
  have := h ha hb
  simp only at this
  omega

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β)
    (L : Nat) (h : ∀ a ∈ xs, (f a).length ≤ L) :
    (xs.flatMap f).length ≤ xs.length*L := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem Flat.no_pair_column (hf : Flat s A B Y H N) (hw : B ≤ A+D)
    (hc : ¬HotPair s A B K N) (ha : A ≤ X) (hb : X < B) :
    hits s X N ≤ H*pairCost D K H := by
  rw [hits_length]
  let cells := (List.range H).map fun j : Nat => (X,Y+j)
  have hsub : columnTimes s X N ⊆ cells.flatMap (fun p => visitTimes s p N) := by
    intro j hj
    obtain ⟨hj',hxj⟩ := mem_columnTimes.mp hj
    obtain ⟨hl,hu⟩ := hf j hj' (by omega) (by omega)
    refine List.mem_flatMap.mpr ⟨(run s j).pos,?_,mem_visitTimes.mpr ⟨hj',rfl⟩⟩
    apply List.mem_map.mpr
    refine ⟨((run s j).pos.2-Y).toNat,List.mem_range.mpr (by omega),?_⟩
    apply Prod.ext <;> simp only <;> omega
  have hn : (columnTimes s X N).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hn.length_le_of_subset hsub)
  have hh := flat_length cells (fun p => visitTimes s p N) (pairCost D K H) (by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply no_pair_local hw hc _ X ha hb
    intro j hj h₁ h₂
    have := (hf j hj h₁ h₂).2
    omega)
  simpa only [cells,List.length_map,List.length_range] using hh

/-- A failed block test attached to a marked column X. The block may
depend on X; neither its vertical offset nor its width is fixed. -/
def ColdColumn (s : State) (N H D K : Nat) (X : Int) : Prop :=
  ∃ a b y : Int, a ≤ X ∧ X < b ∧ b ≤ a+D ∧ b ≤ (run s N).pos.1 ∧
    Flat s a b y H N ∧ ¬HotPair s a b K N

def exceptionBound (H D K : Nat) : Nat := (H+1)^(H*pairCost D K H)

/-- A uniform bound on the number of marked exceptions, regardless of
the distance reached, locations of the blocks, or observation time. -/
theorem cold_column_bound_of_distinct {xs : List Int} (hd : DistinctThrough s A N)
    (hn : xs.Nodup) (hx : ∀ X ∈ xs, A ≤ X ∧ ColdColumn s N H D K X) :
    xs.length ≤ exceptionBound H D K := by
  let alphabet := (List.range H).map (fun j : Nat => (j : Int))
  have h₁ : ∀ X ∈ xs, A ≤ X ∧ X ≤ (run s N).pos.1 := by
    intro X h
    obtain ⟨ha,a,b,_,_,hb,_,he,_⟩ := hx X h
    exact ⟨ha,by omega⟩
  have h₂ : ∀ X ∈ xs, InAlphabet s N alphabet X := by
    intro X h
    obtain ⟨_,a,b,y,ha,hb,_,he,hf,_⟩ := hx X h
    obtain ⟨lo,hl⟩ := hf.narrow he X ha hb
    exact InAlphabet.of_spread s N X lo H hl
  have h₃ : ∀ X ∈ xs, (stack X s N).length ≤ H*pairCost D K H := by
    intro X h
    obtain ⟨_,a,b,y,ha,hb,hD,he,hf,hc⟩ := hx X h
    have hv := hf.no_pair_column hD hc ha hb
    have ht := entries_vs_hits s X N
    rw [ite_eq_right (by omega)] at ht
    omega
  have hb := short_columns hd hn h₁ h₂ h₃
  have he := words_length_bound alphabet (H*pairCost D K H)
  simp only [alphabet,List.length_map,List.length_range] at he
  exact Nat.le_trans hb he

theorem cold_column_bound {xs : List Int} (hp : ¬ PeriodicTail s)
    (h₀ : s.pos.1 < A) (hw : ∀ p : Point, A ≤ p.1 → s.board p = false)
    (hn : xs.Nodup) (hx : ∀ X ∈ xs, A ≤ X ∧ ColdColumn s N H D K X) :
    xs.length ≤ exceptionBound H D K := by
  have hfr : FreshBand s A (run s N).pos.1 N := ⟨h₀,hw,Int.le_refl _⟩
  exact cold_column_bound_of_distinct (hfr.distinct hp) hn hx

/-- Every sufficiently long bounded-height fresh band contains a full
D-by-2 high-visit subrectangle before the chosen horizon. -/
theorem hot_pair_in_band (hp : ¬ PeriodicTail s)
    (hfr : FreshBand s A B N) (hf : Flat s A B Y H N)
    (D K : Nat) (hw : A + exceptionBound H D K + D ≤ B) (hD : 0 < D) :
    ∃ X : Int, A ≤ X ∧ X+D ≤ B ∧ HotPair s X (X+D) K N := by
  apply Classical.byContradiction
  intro h
  let L := exceptionBound H D K + 1
  have hc : ∀ X ∈ columns A L, A ≤ X ∧ ColdColumn s N H D K X := by
    intro X hx
    have ⟨ha,hb⟩ := mem_columns.mp hx
    dsimp [L] at hb
    have he := hfr.crossed
    refine ⟨ha,X,X+D,Y,Int.le_refl _,by omega,Int.le_refl _,by omega,?_,?_⟩
    · exact fun j hj h₁ h₂ => hf j hj (by omega) (by omega)
    · exact fun hh => h ⟨X,ha,by omega,hh⟩
  have hb := cold_column_bound hp hfr.west hfr.white (columns_nodup A L) hc
  simp [columns,L] at hb
  omega

end LangtonsAnt.FinitePassage

