import ActivePulse
import ActiveShort

/-!
# Retaining the actual entry index in archived singleton proofs

No per-cell search or computation is needed here. The original
predicate already checks the entire entry at the stated index.
-/
namespace LangtonsAnt.Bilateral.Active.Tick
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Pulse

variable {s : State} {p q v w o : Point} {r : Direction}
  {es : List Nat} {i j b n t T U : Nat}

theorem transfer_entry (h : AgreesBelow (weight o)
    (run (singleBlackFrame q r w).toState t) (highwaySeed.translate o).toState)
    (ht : t≤U) : By U (singleBlack q) := by
  rw [FiniteState.toState_translate] at h
  have hs := standard_highway_of_entry o h
  have hr := (hs.rotate r).translate (negPoint w)
  have he : translate (negPoint w) (rotateState r (singleBlackFrame q r w).toState) =
      singleBlack q := by
    rw [singleBlackFrame,FiniteState.toState_rotate,inverse_rotateState,
      FiniteState.toState_translate,translate_add,singleBlackFS_toState]
    have hz : addPoint (negPoint w) w=(0,0) := by
      apply Prod.ext <;> simp [addPoint,negPoint] <;> omega
    rw [hz,translate_zero]
  rw [he] at hr
  exact ⟨t,_,ht,diagonal_rotated_southwest r,hr⟩

theorem wide (h : checkSingleBlack q t r w o=true) (ht : t≤U) :
    By U (singleBlack q) := by
  simp only [checkSingleBlack,Bool.and_eq_true] at h
  have hb : ∀ p ∈ (singleBlackFrame q r w).black, InWide p := fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp h.1 p hp)
  have he := checkWideEntry_sound h.2
  rw [FiniteState.toWide_toState _ hb] at he
  exact transfer_entry he ht

theorem fast (h : checkSingleBlackFast q t r w o=true) (ht : t≤U) :
    By U (singleBlack q) := by
  simp only [checkSingleBlackFast,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hb,hp⟩,he⟩ := h
  have hx : ∀ p ∈ (singleBlackFrame q r w).black, InWide p := fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hb p hp)
  have hh := checkIdxEntry_sound he
  rw [WideState.toIdx_toState _ hp,FiniteState.toWide_toState _ hx] at hh
  exact transfer_entry hh ht

theorem fast2 (h : checkSingleBlackFast2 q t r w o=true) (ht : t≤U) :
    By U (singleBlack q) := by
  apply fast (t:=t) (r:=r) (w:=w) (o:=o) _ ht
  simpa only [checkSingleBlackFast2,checkSingleBlackFast,checkIdxEntry2_eq] using h

theorem head : By 23018 (singleBlack (0,0)) := by
  have hb : flip (singleBlack (0,0)).board (0,0) = fun _ => false := by
    funext p
    by_cases h : p=(0,0) <;> simp [flip,singleBlack,h]
  have he : run (singleBlack (0,0)) 1 = pose .west (-1,0) blank := by
    change State.mk (flip (singleBlack (0,0)).board (0,0)) (-1,0) .west=_
    rw [hb] <;> rfl
  have hg : StandardHighwayFrom (run (singleBlack (0,0)) 1) 12080
      (rotatePoint .west (-2,-2)) := by
    rw [he]
    exact (blank_standard.rotate .west).translate (-1,0)
  exact ⟨1+12080,_,by omega,diagonal_rotated_southwest .west,hg.of_run⟩

end LangtonsAnt.Bilateral.Active.Tick

/-!
# The first 35 coordinates, including the initial head

The delay 23,018 is an upper bound from the archived entry
indices, not a claim about the sharp onset.
-/
namespace LangtonsAnt.Bilateral.Active.Tick
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Pulse

variable {s : State} {p q v w o : Point} {r : Direction}
  {es : List Nat} {i j b n t T U : Nat}

def covered := (0,0)::Short.cells

theorem cell (q : Point) (hq : q ∈ Short.cells) : By 23018 (singleBlack q) := by
  simp only [Short.cells,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fast sbCell0001 (by omega)
  · exact fast sbCell0002 (by omega)
  · exact fast sbCell0003 (by omega)
  · exact fast2 sbCell0004 (by omega)
  · exact fast sbCell0005 (by omega)
  · exact fast sbCell0006 (by omega)
  · exact fast sbCell0007 (by omega)
  · exact fast sbCell0008 (by omega)
  · exact fast sbCell0009 (by omega)
  · exact fast sbCell0010 (by omega)
  · exact fast sbCell0011 (by omega)
  · exact fast2 sbCell0012 (by omega)
  · exact fast sbCell0013 (by omega)
  · exact fast sbCell0014 (by omega)
  · exact fast sbCell0015 (by omega)
  · exact fast sbCell0016 (by omega)
  · exact fast sbCell0017 (by omega)
  · exact wide sbCell0018 (by omega)
  · exact fast sbCell0019 (by omega)
  · exact fast sbCell0020 (by omega)
  · exact fast sbCell0021 (by omega)
  · exact fast sbCell0022 (by omega)
  · exact fast sbCell0023 (by omega)
  · exact fast sbCell0024 (by omega)
  · exact fast sbCell0025 (by omega)
  · exact fast sbCell0026 (by omega)
  · exact fast sbCell0027 (by omega)
  · exact fast sbCell0028 (by omega)
  · exact fast sbCell0029 (by omega)
  · exact fast sbCell0030 (by omega)
  · exact fast sbCell0031 (by omega)
  · exact fast sbCell0032 (by omega)
  · exact fast sbCell0033 (by omega)
  · exact fast sbCell0034 (by omega)

theorem first (p : Point) (hp : p ∈ covered) : By 23018 (singleBlack p) := by
  rcases List.mem_cons.mp hp with rfl|hh
  · exact head
  · exact cell p hh

theorem cleared (p : Point) (hp : p ∈ covered) : EventuallyStandard (singleBlack p) := by
  obtain ⟨a,v,_,hv,hg⟩ := first p hp
  exact ⟨a,v,hv,hg⟩

theorem covered_at (h : Short.test Short.cells T=true) (hj : j<T) :
    (run blank j).pos ∈ covered := by
  change ((List.range T).all (fun i => decide ((Short.row (Short.trace T) i).1 ∈ covered)) &&
    (List.range T).all (fun d => (List.range T).any (Short.mark (Short.trace T) (d+1))))=true at h
  rw [Bool.and_eq_true] at h
  have he := List.all_eq_true.mp h.1 j (List.mem_range.mpr hj)
  have hh : (Short.row (Short.trace T) j).1 ∈ covered := of_decide_eq_true he
  rw [Short.blank_row (by omega : j<2*T)] at hh
  exact hh

theorem times (h : Short.test Short.cells T=true) : Ceiling T 23018 :=
  fun _ hj _ => first _ (covered_at h hj)

end LangtonsAnt.Bilateral.Active.Tick

/-!
# A smaller nonstandard roster

We remove exactly 35 certified coordinates from the cover, not
35 arbitrary timestamps. The number left is a list-size bound.
-/
namespace LangtonsAnt.Bilateral.Active.Tick
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Pulse

variable {s : State} {p q v w o : Point} {r : Direction}
  {es : List Nat} {i j b n t T U : Nat}

theorem prefix_eq : SingleSandbox.earlyCells.take 35=covered := by
  rfl

theorem rest {P : Nat} (h : Singleton.Screen p P v t) :
    p ∈ SingleSandbox.earlyCells.drop 35 := by
  have he : (run blank t).pos=p := of_decide_eq_true h.blank.1
  have hm := Atlas.short t h.early
  rw [he,← List.take_append_drop 35 SingleSandbox.earlyCells,prefix_eq] at hm
  exact (List.mem_append.mp hm).resolve_left (fun hp => h.nonstandard (cleared p hp))

theorem nonstandard (hn : ¬EventuallyStandard s) (hd : es.Nodup)
    (hh : ∀ i ∈ es, Total.Early (run s i)) : es.length≤2180 := by
  apply Atlas.discard (m:=35) _ hn hd hh
  rw [prefix_eq]
  exact cleared

theorem absent (hn : ¬Moves s) (hd : es.Nodup)
    (hh : ∀ i ∈ es, Total.Low (run s i)) : es.length≤2180 := by
  apply nonstandard (s:=s) (fun h => hn (Sparse.moves_of_standard h)) hd
  exact fun i hi => ⟨hh i hi,fun he => hn ⟨i,Total.lift he⟩⟩

theorem trigger (h : Many Total.Low s 2180) : Moves s := by
  obtain ⟨es,hd,hh,hl⟩ := h
  exact Classical.byContradiction (fun hn => Nat.not_le_of_lt hl (absent hn hd hh))

end LangtonsAnt.Bilateral.Active.Tick

/-!
# Explicit bounds uniform in the source and interval

All rates below come with additive terms at the endpoint.
-/
namespace LangtonsAnt.Bilateral.Active.Tick
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Window Pulse

variable {s : State} {p q v w o : Point} {r : Direction}
  {es : List Nat} {i j b n t T U : Nat}

def list := blank::covered.map singleBlack

theorem slots (h : Short.test Short.cells T=true) : Labels.book T ⊆ list := by
  intro r hr
  rcases List.mem_cons.mp hr with he|he
  · exact List.mem_cons.mpr (Or.inl he)
  obtain ⟨j,hj,ha⟩ := List.mem_map.mp he
  exact List.mem_cons.mpr (Or.inr
    (List.mem_map.mpr ⟨_,covered_at h (List.mem_range.mp hj),ha⟩))

theorem separate (h : Short.test Short.cells T=true) (hc : Cadence.Cleared T)
    (he : low s 1 i) : Named s list i ∨ Long T (run s i) := by
  rcases Labels.roster hc he with hm|hm
  · obtain ⟨r,hr,hg⟩ := List.mem_map.mp hm.2
    exact Or.inl ⟨hm.1,List.mem_map.mpr ⟨r,slots h hr,hg⟩⟩
  · exact Or.inr hm

theorem pending (h : Short.test Short.cells T=true)
    (hn : ¬EventuallyStandard s) (hc : Cap s 1) : Long T s := by
  obtain ⟨p,hp,hy⟩ := Sparse.model hn hc
  obtain ⟨t,ht,hh⟩ := Labels.count hp hy
  refine ⟨_,t,?_,hh⟩
  apply Nat.le_of_not_gt
  intro hl
  have he : (run blank t).pos=p := of_decide_eq_true ht.1
  have hm := covered_at h hl
  rw [he] at hm
  exact hn (Sparse.pull hy (cleared p hm))

theorem gap (hn : ¬EventuallyStandard s) (ha : low s 1 i)
    (hb : low s 1 j) (hi : i<j) : i+86≤j :=
  Long.spacing Short.certified
    (pending Short.checked (fun h => hn h.of_run) ha) hi
    (pending Short.checked (fun h => hn h.of_run) hb)

theorem tight (hn : ¬EventuallyStandard s) (h : Sampled (low s 1) b n es) :
    es.length≤(n-1)/86+1 ∧ 86*es.length≤n+85 := by
  have hh : Sampled (fun i => Long 85 (run s i)) b n es := by
    refine ⟨h.1,?_⟩
    intro i hi
    obtain ⟨hb,hg,hc⟩ := h.2 i hi
    exact ⟨hb,hg,pending Short.checked (fun h => hn h.of_run) hc⟩
  have he := Labels.quotient Short.certified hh
  have hx := h.size
  omega

theorem one (h : Sampled (low s 1) b n es) :
    es.length≤36+((n-1)/86+1) ∧ 86*es.length≤n+3181 := by
  obtain ⟨ys,hy,hl⟩ := split_labels h
    (fun _ => separate Short.checked Short.certified.cleared)
  have hg : list.length=36 := rfl
  rw [hg] at hl
  have he := Labels.quotient Short.certified hy
  have hx := h.size
  omega

theorem ceiling : Ceiling 85 23018 := times Short.checked

theorem budget : Budget 85 14492877724 := by
  exact Pulse.explicit Short.certified.marker ceiling

theorem before (h : Sampled (Pre s 2) b n es) :
    86*es.length≤n+14492877724 :=
  budget.1 _ _ _ _ h

theorem two (hs : ¬Moves s ∨ EventuallyStandard s)
    (h : Sampled (low s 2) b n es) : 86*es.length≤n+14492877724 :=
  budget.2 s hs _ _ _ h

end LangtonsAnt.Bilateral.Active.Tick
