import FluxSpan
import SiteRatio

/-!
# Distinct support versus exterior and initially black sites
-/

namespace LangtonsAnt.NearAxis.Flux
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_nodup seen_mem)

def exterior (a b L U : Int) (s : State) (n : Nat) : List Point :=
  (seen (trace s) n).filter fun p => decide (level a b p<L ∨ U<level a b p)

def ink (a b L U : Int) (s : State) (n : Nat) : List Point :=
  (seen (trace s) n).filter fun p =>
    decide (L≤level a b p ∧ level a b p≤U ∧ s.board p=true)

def factor (a b : Int) : Nat := 11*(reach a b).toNat

private def sheet (a b U Y : Int) (height : Nat) : List Point :=
  (List.range height).flatMap fun j : Nat =>
    (List.range 11).map fun i : Nat => ((U-b*(Y+j))/a-i,Y+j)

private theorem sheet_length (a b U Y : Int) (height : Nat) :
    (sheet a b U Y height).length = 11*height := by
  simp only [sheet,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat,Nat.mul_comm height 11]

variable {a b L U Y : Int} {s : State} {n height : Nat} {q : Point}

private theorem sheet_mem (ha : 0<a) (hw : U-L<bound a b)
    (hl : L≤level a b q) (hu : level a b q≤U)
    (hy : Y≤q.2) (hz : q.2<Y+height) : q∈sheet a b U Y height := by
  have h₀ : U-L<11*a := by
    simp only [bound,cost,gap] at hw
    omega
  unfold level at hl hu
  have h₁ : q.1≤(U-b*q.2)/a := by
    apply (Int.le_ediv_iff_mul_le ha).mpr
    rw [Int.mul_comm]
    omega
  have h₂ : (U-b*q.2)/a<q.1+11 := by
    apply (Int.ediv_lt_iff_lt_mul ha).mpr
    rw [Int.add_mul,Int.mul_comm q.1]
    omega
  apply List.mem_flatMap.mpr
  refine ⟨(q.2-Y).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [show Y+((q.2-Y).toNat:Int)=q.2 by omega]
  exact List.mem_map.mpr ⟨((U-b*q.2)/a-q.1).toNat,List.mem_range.mpr (by omega),
    by apply Prod.ext <;> simp only <;> omega⟩

theorem ink_le {seed : List Point} (hs : ∀ p, s.board p=true → p∈seed)
    (a b L U : Int) (n : Nat) : (ink a b L U s n).length≤seed.length := by
  have hd : (ink a b L U s n).Nodup := (seen_nodup _ _).sublist List.filter_sublist
  apply hd.length_le_of_subset
  intro p hp
  exact hs p (of_decide_eq_true (List.mem_filter.mp hp).2).2.2

/-- Separate covers for the exterior positions and the initially black
interior positions, all restricted to queries at times below n. -/
theorem range_cover (ha : 0<a) (hw : U-L<bound a b) (leaks seeds : List Point)
    (he : ∀ i, i<n → (level a b (trace s i)<L ∨ U<level a b (trace s i)) → trace s i∈leaks)
    (hi : ∀ i, i<n → L≤level a b (trace s i) → level a b (trace s i)≤U →
      s.board (trace s i)=true → trace s i∈seeds) :
    rangeSize s n ≤ factor a b*(leaks.length+seeds.length+2)+33+leaks.length := by
  let rows := (leaks++seeds).map Prod.snd
  obtain ⟨Y,hY⟩ := two_sides ha hw rows (s:=s) (n:=n) (by
    intro i hit hp
    apply List.mem_map.mpr
    refine ⟨trace s i,List.mem_append.mpr ?_,rfl⟩
    by_cases h : level a b (trace s i)<L ∨ U<level a b (trace s i)
    · exact Or.inl (he i hit h)
    right
    apply hi i hit (by omega) (by omega)
    change level a b (trace s i)<L ∨ U<level a b (trace s i) ∨ s.board (trace s i)=true at hp
    rcases hp with hl|hu|hb
    · omega
    · omega
    · exact hb)
  let ht := (reach a b).toNat*(rows.length+2)+3
  have heq : (ht:Int)=reach a b*((rows.length:Int)+2)+3 := by
    simp only [ht, Int.natCast_add,Int.natCast_mul,
      Int.toNat_of_nonneg (Int.le_of_lt (positive ha b))]
    rfl
  have hsub : seen (trace s) n ⊆ sheet a b U Y ht ++ leaks := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
    apply List.mem_append.mpr
    by_cases h : level a b (trace s i)<L ∨ U<level a b (trace s i)
    · exact Or.inr (he i hi h)
    left
    obtain ⟨hl,hu⟩ := hY i (by omega)
    exact sheet_mem ha hw (by omega) (by omega) hl (by unfold trace;omega)
  have hlen := (seen_nodup _ _).length_le_of_subset hsub
  rw [List.length_append,sheet_length] at hlen
  simp only [ht,rows,List.length_map,List.length_append] at hlen
  rw [Nat.mul_add 11 _ 3,←Nat.mul_assoc] at hlen
  exact hlen

theorem local_bound (s : State) (n : Nat) (ha : 0<a) (hw : U-L<bound a b) :
    rangeSize s n ≤ factor a b*((exterior a b L U s n).length+(ink a b L U s n).length+2)
      +33+(exterior a b L U s n).length := by
  apply range_cover ha hw
  · intro i h he
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,h,rfl⟩,decide_eq_true he⟩
  · intro i h hl hu hb
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,h,rfl⟩,decide_eq_true ⟨hl,hu,hb⟩⟩

end LangtonsAnt.NearAxis.Flux
