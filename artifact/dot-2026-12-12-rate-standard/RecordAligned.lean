import RecordEmbedding

/-!
# Aligned standard record masks

At every aligned block after the first, all possible historical
records lie in four specific phases. The exact eventual mass of four
records makes this inclusion an equality sufficiently late.
-/
namespace LangtonsAnt.FinitePassage.Span
open Stencil

variable {s : State} {T : Nat} {v : Point} {a b c d : Int}

theorem aligned_reads (h : StandardHighwayFrom s T v) (k i : Nat) :
    readColor s (T+104*k+i)=certifiedColor i := by
  rw [Nat.add_assoc,h.2,standardColor_eq_certifiedColor,certifiedColor,certifiedColor,
    show (104*k+i)%104=i%104 by omega]

theorem standard_components (h : StandardHighwayFrom s T v) :
    v.1.natAbs=2 ∧ v.2.natAbs=2 := by
  have hx := (tracking s 0 0 0 0 T (aligned_reads h 0) 104).1.pos
  rw [h.1 T (Nat.le_refl T) |>.1] at hx
  have he : v=(trace (run s T).dir 104).pos := by
    simp only [addPoint,Prod.mk.injEq] at hx
    exact Prod.ext (by omega) (by omega)
  rw [he]
  have hc := checked (run s T).dir
  exact ⟨hc.1,hc.2.1⟩

theorem standard_sublist (h : StandardHighwayFrom s T v) (a b c d : Int) (k : Nat) :
    (events s a b c d (T+104*k+104) 104).Sublist offsets := by
  have ht := (tracking s a b c d _ (aligned_reads h k) 208).2
  have hf : (events s a b c d (T+104*k+104) 104).filter possible=
      events s a b c d (T+104*k+104) 104 := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨hm,he⟩ := List.mem_filter.mp hi
    have hl := List.mem_range.mp hm
    apply late_possible (d:=(run s (T+104*k)).dir)
    apply ht _ (by omega)
    rw [←Nat.add_assoc]
    exact he
  rw [←hf,←listed]
  exact List.filter_sublist.filter _

theorem standard_aligned (h : StandardHighwayFrom s T v) (a b c d : Int) :
    ∃ K, ∀ k≥K, events s a b c d (T+104*k) 104=offsets := by
  obtain ⟨U,_,_,hm⟩ := event_schedule h.1 a b c d
  obtain ⟨hx,hy⟩ := standard_components h
  refine ⟨U+1,fun k hk => ?_⟩
  have hs := standard_sublist h a b c d (k-1)
  rw [show T+104*(k-1)+104=T+104*k by omega] at hs
  apply hs.eq_of_length
  have he := hm (T+104*k) (by omega) 1
  rw [Nat.mul_one,hx,hy] at he
  exact he

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.standard_components
#print axioms LangtonsAnt.FinitePassage.Span.standard_sublist
#print axioms LangtonsAnt.FinitePassage.Span.standard_aligned
