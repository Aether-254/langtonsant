import ShapeNormal
import ShapeCone

/-! One finite decision for *every* unequal positive normal, reduced
or not, at fixed normalized width. No normal is supplied to the test. -/

namespace LangtonsAnt.Oblique.Test
open DiagonalStrip

variable {H : Nat} {bits : List Bool}

instance (v : Point) : Decidable (tilted v) := by unfold tilted; infer_instance

def tiltedGeometry (H : Nat) (bits : List Bool) (d : Direction) :=
  let v := vector d bits
  decide (tilted v) && geometry (intrinsic H v) d bits

def unequalWord (H : Nat) (bits : List Bool) :=
  decide (0 < bits.length) && checkConsistentWord bits.length (cyclicBits bits) &&
    ([.north,.east,.south,.west] : List Direction).any (tiltedGeometry H bits)

def unequalWords (H : Nat) :=
  (binaryWords (periodCap 0 H)).filter (unequalWord H)

def anyUnequal (H : Nat) := !(unequalWords H).isEmpty

theorem unequalWord_iff :
    unequalWord H bits = true ↔
    0 < bits.length ∧ ConsistentWord bits.length (cyclicBits bits) ∧
      ∃ d, tilted (vector d bits) ∧ geometry (intrinsic H (vector d bits)) d bits = true := by
  simp only [unequalWord, tiltedGeometry, Bool.and_eq_true, decide_eq_true_eq,
    checkConsistentWord_iff, List.any_eq_true]
  constructor
  · rintro ⟨⟨hp,hc⟩,d,_,hg⟩
    exact ⟨hp,hc,d,hg⟩
  · rintro ⟨hp,hc,d,hg⟩
    exact ⟨⟨hp,hc⟩,d,by cases d <;> simp,hg⟩

theorem realize_unequal (h : bits ∈ unequalWords H) :
    ∃ s : State, ∃ v : Point, FiniteSupport s.board ∧ Slanted H s ∧
      tilted v ∧ HighwayFrom s 0 bits.length v ∧
      (∀ n, readColor s n = cyclicBits bits n) ∧ ¬ EventuallyStandard s := by
  obtain ⟨hp,hc,d,ht,hg⟩ := unequalWord_iff.mp (List.mem_filter.mp h).2
  obtain ⟨s,v,hf,rfl,hh,hr⟩ := oriented_realization hp hc d
  rw [vector_eq hr hh] at ht hg
  have he := ((geometry_spec hr hh hp).mp hg).2
  obtain ⟨B,hB⟩ := fits_tube.mp he
  obtain ⟨hx,hy,hn⟩ := ht
  exact ⟨s,v,hf,⟨_,_,hy,hx,hn,he⟩,⟨hx,hy,hn⟩,hh,hr,not_standard_of_unequal hB hy hx hn⟩

theorem extract_unequal {s : State} (hf : FiniteSupport s.board) (h : Slanted H s) :
    ∃ t, ∃ bits ∈ unequalWords H, ∀ i, readColor s (t+i) = cyclicBits bits i := by
  obtain ⟨t,P,v,hp,hb,hh,ht,hs,hv⟩ := h.pump hf
  obtain ⟨b,hb,hl,hr⟩ := extract_at hf hs hp hb hh hv
  obtain ⟨hp',hc,_⟩ := accepted_iff.mp (List.mem_filter.mp hb).2
  have hh' : HighwayFrom (run s t) 0 b.length v := by
    intro i _
    rw [hl]
    simpa only [← run_add,Nat.add_assoc] using hh (t+i) (by omega)
  have hr' (i : Nat) : readColor (run s t) i = cyclicBits b i := by
    simpa only [readColor,run_add] using hr i
  refine ⟨t,b,List.mem_filter.mpr ⟨(List.mem_filter.mp hb).1,
    unequalWord_iff.mpr ⟨hp',hc,(run s t).dir,?_⟩⟩,hr⟩
  rw [vector_eq hr' hh']
  exact ⟨ht,(geometry_spec hr' hh' hp').mpr ⟨hv,hs.suffix t⟩⟩

theorem anyUnequal_iff (H : Nat) :
    anyUnequal H = true ↔
      ∃ s : State, FiniteSupport s.board ∧ ∃ a b T : Nat, ∃ B : Int,
        0 < a ∧ 0 < b ∧ a ≠ b ∧ Tube s T a b B (H * min a b) := by
  rw [anyUnequal, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro hn
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨s,_,hf,⟨a,b,ha,hb,hne,hs⟩,_⟩ := realize_unequal hb
    obtain ⟨B,hB⟩ := fits_tube.mp hs
    exact ⟨s,hf,a,b,0,B,ha,hb,hne,hB⟩
  · rintro ⟨s,hf,a,b,T,B,ha,hb,hne,hB⟩ he
    have h : Slanted H (run s T) := by
      refine ⟨a,b,ha,hb,hne,fits_tube.mpr ⟨B,?_⟩⟩
      intro i _
      rw [← run_add]
      exact hB _ (by omega)
    obtain ⟨_,w,hw,_⟩ := extract_unequal (finiteSupport_run s hf T) h
    rw [he] at hw
    contradiction

theorem unequal_refutes (h : anyUnequal H = true) : ¬ HighwayConjecture := by
  rw [anyUnequal, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨s,_,hf,_,_,_,_,hs⟩ := realize_unequal hb
  exact fun hc => hs (hc s hf)

end LangtonsAnt.Oblique.Test
