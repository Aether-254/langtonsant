import QuietMaximum

/-!
# The exactness reduction survives a fixed initial ink budget

Use the finite dictionary at budget C for the first W reads.
The maximizer can be padded to exactly C black sites without
changing any of the W+n read bits needed by n quiet transitions.
In a shifted window the budget is tested at a−W, not at a.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Pigment.Ledger (tape model)
open Pigment.Scribe (guess)
open Lexicon (mark)

def restricted (W C : Nat) := score W (Pigment.Gloss.dictionary W C)

variable {s z : State} {W a j n C : Nat}

theorem test (hW : 0<W) (ha : W≤a) :
    mark s W a n=0 ↔
      ∀ i<n, guess (readSuffix s W (a+i))=readColor s (a+i) ∧
        accepts (readSuffix s W (a+i))=true := by
  constructor
  · intro hz i hi
    obtain ⟨hm,he⟩ := Lexicon.empty hz hi
    exact ⟨(correct s (by omega)).mpr hm,(accepted hW (by omega) hm).mpr he⟩
  · intro h
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hb,hc⟩ := h n (Nat.lt_succ_self _)
      have hm := (correct s (by omega : W≤a+n)).mp hb
      have he := (accepted hW (by omega) hm).mp hc
      rw [Lexicon.split,ih (fun i hi => h i (by omega)),Nat.zero_add]
      simp [mark,sumFrom,eventMass,bitInt,hm,he]

theorem congruent (hW : 0<W) (e : tape s (W+n)=tape z (W+n)) :
    mark s W W n=0 ↔ mark z W W n=0 := by
  rw [test hW (Nat.le_refl _),test hW (Nat.le_refl _)]
  have h := Pigment.Ledger.tape_eq.mp e
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have he : readSuffix s W (W+i)=readSuffix z W (W+i) := by
    unfold readSuffix
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    exact h _ (by omega)
  rw [he,h (W+i) (by omega)]

theorem restricted_bound (f : FiniteState) (hW : 0<W)
    (hc : (f.run j).black.length≤C) (hz : mark f.toState W (j+W) n=0) :
    n≤restricted W C := by
  have hh : readSuffix f.toState W (j+W)∈Pigment.Gloss.dictionary W C := by
    rw [←Lexicon.repr,Nat.add_sub_cancel,←FiniteState.toState_run]
    exact Pigment.Gloss.completeness _ hc _
  exact Nat.le_trans (upper hW (by omega) hz) (lower W hh)

theorem pool (W C : Nat) : Pigment.Gloss.dictionary W C ≠ [] :=
  List.ne_nil_of_mem (Pigment.Gloss.completeness finiteBlank (Nat.zero_le C) W)

theorem restricted_witness (hW : 0<W) (hn : n≤restricted W C) :
    ∃ f : FiniteState, f.pos=(0,0) ∧ f.dir=.north ∧ f.black.Nodup ∧
      f.black.length=C ∧ mark f.toState W W n=0 := by
  obtain ⟨x,hx,hh⟩ := attained W (pool W C)
  have ht : x∈Pigment.Prism.tree W := by
    exact Pigment.Prism.tree_iff.mpr ⟨_,(Pigment.Gloss.sound hx).1⟩
  have hz := (reachable hW ht).mpr (show n≤reach W x by rw [hh];exact hn)
  have hu := Pigment.Gloss.completeness (model x) (Pigment.Gloss.sound hx).2 (W+n)
  obtain ⟨f,hd,hc,hp,hd',he⟩ := Pigment.Gloss.exact_count.mp hu
  exact ⟨f,hp,hd',hd,hc,(congruent hW he).mpr hz⟩

theorem by_count (hW : 0<W) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C ∧ mark f.toState W W n=0) ↔
      n≤restricted W C := by
  constructor
  · rintro ⟨f,_,hc,hz⟩
    exact restricted_bound (j:=0) f hW (Nat.le_of_eq hc) (by simpa using hz)
  · intro hn
    obtain ⟨f,_,_,hd,hc,hz⟩ := restricted_witness hW hn
    exact ⟨f,hd,hc,hz⟩

end LangtonsAnt.BlackCountBound.Sluice.Exact
