import SuffixLexicon
import TimeReversal

/-!
# A first white read which is not revisited forces a black eviction

For cache width W>0 consider the W+1 queried positions at times
j,…,j+W. The forbidden revisit interval includes the final query.
At transition j+W the first position leaves the history, and is
still black because the query at j was white.

Reversing a W+1-read edge uses reverseC at time W from its start.
The query order reverses and every read bit is complemented.
No extra step and no terminal query j+W+1 are included.
-/

namespace LangtonsAnt.BlackCountBound.Sluice
open TimeReversal
open Pigment.Ledger (tape First)

def Exposed (s : State) (j W : Nat) :=
  readColor s j=false ∧ ∀ k, j<k → k≤j+W → (run s k).pos≠(run s j).pos

def reverseBits (w : List Bool) := w.reverse.map Bool.not

variable {s : State} {W j i : Nat} {x : List Bool}

theorem stays (h : Exposed s j W) :
    (run s (j+W+1)).board (run s j).pos=true := by
  induction W with
  | zero =>
    rw [Nat.add_zero,run_succ]
    have hc := h.1
    unfold readColor at hc
    simp only [step,flip_same,hc,Bool.not_false]
  | succ W ih =>
    have hn := h.2 (j+(W+1)) (by omega) (Nat.le_refl _)
    have ht := ih ⟨h.1,fun k hk hu => h.2 k hk (by omega)⟩
    rw [show j+W+1=j+(W+1) by omega] at ht
    rw [run_succ]
    simpa only [step,flip,ite_eq_right (Ne.symm hn)] using ht

theorem eviction (hW : 0<W) (h : Exposed s j W) :
    (run s j).pos∈cacheEviction s W (j+W) := by
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_filter.mpr ⟨(mem_recentCells _ _ _ _).mpr
      ⟨j,by omega,Nat.le_refl _,rfl⟩,stays h⟩
  · apply decide_eq_true
    intro hh
    obtain ⟨k,hk,hu,he⟩ := (mem_recentCells _ _ _ _).mp hh
    exact h.2 k (by omega) (by omega) he

theorem twice (x : List Bool) : reverseBits (reverseBits x)=x := by
  simp [reverseBits,List.map_reverse,Function.comp_def]

theorem back (s : State) (W : Nat) :
    tape (reverseC (run s W)) (W+1)=reverseBits (tape s (W+1)) := by
  apply List.ext_getElem (by simp [tape,reverseBits])
  intro i hi _
  have ht : i≤W := by simp [tape] at hi;omega
  simp only [tape,reverseBits,List.getElem_map,List.getElem_reverse,List.getElem_range,
    List.length_map,List.length_range,Nat.add_sub_cancel]
  have hh := read_reverseC_run s (W-i) i
  rwa [Nat.sub_add_cancel ht] at hh

theorem reverse_word (hx : x∈Pigment.Prism.tree (W+1)) :
    reverseBits x∈Pigment.Prism.tree (W+1) := by
  obtain ⟨s,rfl⟩ := Pigment.Prism.tree_iff.mp hx
  exact Pigment.Prism.tree_iff.mpr ⟨_,back s W⟩

theorem positions (s : State) (hi : i≤W) :
    (run (reverseC (run s W)) (W-i)).pos=(run s i).pos := by
  have ht := run_reverseC_run s i (W-i)
  rw [Nat.add_sub_of_le hi] at ht
  have hx := congrArg State.pos ht
  exact hx

theorem exposed (h : tape (run s j) (W+1)=reverseBits (x++[true]))
    (hf : Pigment.Prism.openBit x=true) : Exposed s j W := by
  let t := run s j
  have hb := back t W
  change tape t (W+1)=_ at h
  rw [h,twice,Pigment.Gloss.tape_succ] at hb
  obtain ⟨hx,hy⟩ := List.append_inj' hb rfl
  have ho : First (reverseC (run t W)) W :=
    (Pigment.Prism.bit _ _).mp (hx ▸ hf)
  have he := read_reverseC_run t 0 W
  rw [Nat.zero_add] at he
  have hc := List.singleton_inj.mp hy
  rw [he] at hc
  constructor
  · have hh : readColor t 0=false := by simpa using hc
    exact hh
  · intro k hk hu hq
    have ha := ho (W-(k-j)) (by omega)
    have ht : (run (reverseC (run t W)) W).pos=t.pos := by
      simpa only [Nat.sub_zero,run_zero] using positions t (W:=W) (Nat.zero_le W)
    rw [positions t (by omega : k-j≤W),ht] at ha
    unfold t at ha
    rw [←run_add,Nat.add_sub_of_le (by omega : j≤k)] at ha
    exact ha hq

end LangtonsAnt.BlackCountBound.Sluice
