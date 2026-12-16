import QuietComplete

/-!
# The exact quiet-length function at a prescribed startup time

The search only needs the a-read tree when a≤W. At a=0 its
only key is empty, so the blank board itself attains the longest
quiet prefix. At and beyond a=W the function is defined by
the full-history optimum; its realization is proved separately.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Start
open Pigment.Ledger (tape model Covered)
open Pigment.Prism (tree)
open Lexicon (mark)

def pool (W a : Nat) := (tree a).map (grow (W-a))
def initial (W a : Nat) := W-a+Exact.score W (pool W a)
def peak (W a : Nat) := initial W (min a W)

variable {s : State} {W a n : Nat} {x : List Bool}

theorem early (ha : a≤W) : peak W a=initial W a := by
  rw [peak,Nat.min_eq_left ha]

theorem filled (ha : W≤a) : peak W a=Exact.Q W := by
  rw [peak,Nat.min_eq_right ha,initial,pool,Nat.sub_self,Nat.zero_add]
  have hh : grow 0=id := by funext x;rfl
  rw [hh,List.map_id]
  rfl

theorem available (W a : Nat) : pool W a≠[] := by
  simpa [pool] using Exact.nonempty a

theorem dominates (ha : a≤W) (hx : x∈tree a) : time W a x≤peak W a := by
  rw [early ha,initial,time]
  exact Nat.add_le_add_left (Exact.lower W (List.mem_map_of_mem hx)) _

theorem attains (ha : a≤W) : ∃ x∈tree a, time W a x=peak W a := by
  obtain ⟨y,hy,he⟩ := Exact.attained W (available W a)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨x,hx,by rw [time,he,early ha,initial]⟩

theorem upper (hW : 0<W) (hz : mark s W a n=0) : n≤peak W a := by
  by_cases ha : a≤W
  · exact Nat.le_trans (at_most hW ha hz)
      (dominates ha (Pigment.Prism.tree_iff.mpr ⟨_,rfl⟩))
  rw [filled (by omega : W≤a)]
  exact Exact.bounded hW (by omega) hz

theorem early_witness (hW : 0<W) (ha : a≤W) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length≤a ∧ Covered f a ∧
      mark f.toState W a (peak W a)=0 := by
  obtain ⟨x,hx,he⟩ := attains ha
  obtain ⟨hd,hl,hc,_⟩ := Exact.model_initial hx
  exact ⟨model x,hd,hl,hc,(fixed hW ha hx).mpr (Nat.le_of_eq he.symm)⟩

theorem first (W : Nat) : peak W 0=W+Exact.reach W (grow W []) := by
  obtain ⟨x,hx,he⟩ := attains (Nat.zero_le W)
  have hn := List.length_eq_zero_iff.mp (Pigment.Prism.width hx)
  rw [←he,hn,time,Nat.sub_zero]

theorem blank_iff (hW : 0<W) : mark blank W 0 n=0 ↔ n≤peak W 0 := by
  have hx : []∈tree 0 := Pigment.Prism.tree_iff.mpr ⟨blank,rfl⟩
  rw [first]
  have hh := fixed (n:=n) hW (Nat.zero_le W) hx
  rwa [show model []=finiteBlank by rfl,finiteBlank_toState,time,Nat.sub_zero] at hh

theorem uncovered (W a : Nat) : W-a≤peak W a := by
  by_cases ha : a≤W
  · rw [early ha,initial]
    exact Nat.le_add_right _ _
  rw [Nat.sub_eq_zero_of_le (by omega : W≤a)]
  exact Nat.zero_le _

end LangtonsAnt.BlackCountBound.Sluice.Start
