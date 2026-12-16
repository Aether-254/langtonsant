import SignGridWindow

/-!
# From pairwise distances to late agreement of the raw reads

Here the two ants need not be translates, or have the same heading.
The metric first transfers pointwise transience. Passing to the raw
read uses an additional, explicit escape of both reference colorings.
-/

namespace LangtonsAnt.SignTrace.Grid
open Delta (EndAt Transient ActiveFinite)

variable {s z : State} {T U D E P : Nat} {v : Point}

theorem symm (h : Equal s z T U) : Equal z s U T := fun _ _ => (h _ _).symm

theorem first (h : Equal s z T U) (j : Nat) : H s T j=H z U j := h 0 j

theorem transient (h : Equal s z T U) (ht : Transient s) : Transient z := by
  intro q
  by_cases hx : ∃ i, (run z (U+i)).pos=q
  · obtain ⟨i,rfl⟩ := hx
    obtain ⟨B,hb⟩ := ht (run s (T+i)).pos
    refine ⟨U+B,?_⟩
    intro j hj he
    obtain ⟨k,hk⟩ := Nat.le.dest (show U≤j by omega)
    rw [←hk] at he
    exact hb _ (by omega : B≤T+k) ((partition.mp h k i).mpr he)
  refine ⟨U,?_⟩
  intro j hj he
  exact hx ⟨j-U,by rwa [Nat.add_sub_cancel' hj]⟩

theorem transience (h : Equal s z T U) : Transient s ↔ Transient z :=
  ⟨transient h,transient (symm h)⟩

theorem raw_after (h : ∀ j, H s T j=H z U j)
    (hd : EndAt s T D) (he : EndAt z U E) (j : Nat) (hs : D≤T+j) (hz : E≤U+j) :
    readColor s (T+j)=readColor z (U+j) := by
  have hh := (row (n:=j+1)).mp (fun k _ => h k) j (by omega)
  rwa [bit,bit,hd.clear _ hs,he.clear _ hz,Bool.xor_false,Bool.xor_false] at hh

theorem align (h : Equal s z T U) (hs : ActiveFinite s) (hz : ActiveFinite z)
    (ht : Transient s) :
    ∃ L, ∀ j, L≤j → readColor s (T+j)=readColor z (U+j) := by
  obtain ⟨D,hd⟩ := Delta.all_iff.mpr ⟨ht,hs⟩ T
  obtain ⟨E,he⟩ := Delta.all_iff.mpr ⟨transient h ht,hz⟩ U
  exact ⟨max (D-T) (E-U),fun j hj => raw_after (first h) hd he j (by omega) (by omega)⟩

theorem active (hf : FiniteSupport s.board) : ActiveFinite s := by
  obtain ⟨X,h⟩ := hf
  exact ⟨X,fun _ hh => h _ hh⟩

theorem physical (h : HighwayFrom s T P v) : Equal s s T (T+P) := by
  apply partition.mpr
  intro i j
  rw [show T+P+i=T+i+P by omega,show T+P+j=T+j+P by omega,
    (h _ (by omega : T≤T+i)).1,(h _ (by omega : T≤T+j)).1]
  constructor
  · intro he;rw [he]
  intro he
  simp only [Prod.mk.injEq] at he
  apply Prod.ext <;> omega

end LangtonsAnt.SignTrace.Grid
