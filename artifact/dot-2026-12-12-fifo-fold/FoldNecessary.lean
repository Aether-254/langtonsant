import FoldPalette

/-!
# Necessary FIFO criterion for translating highways

The finite witness is a list of normalized launch heights at one
selected column. There is no width assumption and no hypothesis of
finite returns: those used in the tape are derived from the actual
periodic shift. Initial white cells are needed only in the panel.
-/

namespace LangtonsAnt
namespace FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {T P e : Nat} {v : Point} {X : Int}

theorem Panel.witness (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hw : ∀ p : Point, X≤p.1 ∧ p.1<X+v.1 → s.board p=false)
    (hc : 4*(v.1.toNat*eastCount s (e+1+P) X) ≤ P+2*v.1.toNat) :
    ∃ a l, eastEntries X s (e+1+P)=a::l ∧
      accepts v P (l.map (fun i => row s i-row s a))=true := by
  obtain ⟨a,l,he,ht⟩ := h.replay hl hw
  refine ⟨a,l,he,?_⟩
  rw [accepts,Bool.and_eq_true,admissible_iff]
  refine ⟨⟨?_,?_⟩,ht⟩
  · rw [eastCount,he,List.length_cons] at hc
    rw [List.length_map]
    exact bound_of_count h.advance hc
  · have hu : (eastEntries X s (e+1+P)).map (fun i => row s i-row s a)=
        0::l.map (fun i => row s i-row s a) := by
      rw [he,List.map_cons,Int.sub_self]
    rw [←hu]
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    rw [show row s i-row s a-(row s j-row s a)=row s i-row s j by omega]
    exact h.in_alphabet (mem_eastEntries.mp hi).2 (mem_eastEntries.mp hj).2

end FreshPieces.Fold

open FreshPieces FreshPieces.Fold EastExcursionReplay

variable {s : State} {T P : Nat} {v : Point}

/-- Arbitrarily far panels have a selected low-traffic residue with a
successful FIFO replay of the actual east entries, in chronological order. -/
theorem HighwayFrom.fold_witness (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hm : 0<v.1) (K : Int) :
    ∃ X e a l, K≤X ∧ Fold.Panel s T P v X ∧ LastEastCrossing s X e ∧
      eastEntries X s (e+1+P)=a::l ∧
      Fold.accepts v P (l.map (fun i => Fold.row s i-Fold.row s a))=true := by
  obtain ⟨R,hr,hw⟩ := far_panel h hf hm
  have hu : Fold.Panel s T P v (max K R) := by
    refine ⟨h,hm,hr.period,?_⟩
    intro j hj
    have := hr.far j hj
    omega
  obtain ⟨X,hx,_,hp,hc⟩ := hu.choose
  obtain ⟨e,hl⟩ := hp.last
  obtain ⟨a,l,he,ht⟩ := hp.witness hl (fun p ph => hw p (by omega)) (hc _)
  exact ⟨X,e,a,l,by omega,hp,hl,he,ht⟩

theorem HighwayFrom.fold_possible (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hm : 0<v.1) : Fold.possible v P=true := by
  obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := h.fold_witness hf hm 0
  rw [Fold.accepts,Bool.and_eq_true] at ht
  exact Fold.possible_iff.mpr ⟨_,ht⟩

#print axioms FreshPieces.Fold.Panel.witness
#print axioms HighwayFrom.fold_witness
#print axioms HighwayFrom.fold_possible

end LangtonsAnt
