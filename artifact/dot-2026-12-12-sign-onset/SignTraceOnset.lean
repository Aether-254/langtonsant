import SignOnsetContact
import SignTraceHighway

/-!
# Primitive clock of affine Hamming steps

The primitive period is exactly the physical primitive period.
The two starts are governed by the last disagreement of the
observed and true read streams, i.e. the last initial-black query.
-/

namespace LangtonsAnt.SignTrace.Onset
open BlackCountBound.Sluice.HueMarks (cost)

variable {s : State} {u a L p T P : Nat} {v : Point} {d : Int}

theorem of_affine (hf : FiniteSupport s.board) (h : Affine s T P d) (hp : 0<P) :
    ∃ u a L p w, Clocks s s.board u a L p w := by
  obtain ⟨U,w,hw⟩ := (affine_translation hf).mp ⟨T,d,h⟩
  exact exists_clocks hw hp hf

theorem allowed (h : Clocks s s.board u a L p v) :
    (∃ d, Affine s T P d) ↔ P=0 ∨ a≤T ∧ p∣P :=
  affine_iff.trans (h.observed.law T P)

theorem criterion (h : Clocks s s.board u a L p v) :
    Affine s T P d ↔ (P=0 ∨ a≤T ∧ p∣P) ∧ (cost s (T+P):Int)-cost s T=d := by
  constructor
  · intro he
    exact ⟨(allowed h).mp ⟨d,he⟩,he T (Nat.le_refl _)⟩
  rintro ⟨hh,hd⟩
  obtain ⟨e,he⟩ := (allowed h).mpr hh
  have hh' : e=d := (he T (Nat.le_refl _)).symm.trans hd
  exact hh' ▸ he

theorem primitive (h : Clocks s s.board u a L p v) :
    ∃ e, Affine s a p e :=
  affine_iff.mpr (base h.observed)

theorem earliest (h : Clocks s s.board u a L p v) (hp : 0<P)
    (he : Affine s T P d) : a≤T ∧ p≤P ∧ p∣P := by
  have hh := ((allowed h).mp ⟨_,he⟩).resolve_left (by omega)
  exact ⟨hh.1,Nat.le_of_dvd hp hh.2,hh.2⟩

theorem floor (h : Clocks s s.board u a L p v) (hf : FiniteSupport s.board) :
    ∃ e, 8≤e ∧ Affine s a p e := by
  obtain ⟨e,he⟩ := primitive h
  exact ⟨e,growth hf h.motion.pos he,he⟩

theorem classification (hf : FiniteSupport s.board) (hg : HighwayFrom s T P v)
    (hp : 0<P) :
    ∃ u a L p w, Clocks s s.board u a L p w ∧ Fork u a L ∧
      (∃ e, 8≤e ∧ Affine s a p e) ∧
      (∀ U Q, (∃ z, HighwayFrom s U Q z) ↔ Q=0 ∨ u≤U ∧ p∣Q) ∧
      ∀ U Q, (∃ d, Affine s U Q d) ↔ Q=0 ∨ a≤U ∧ p∣Q := by
  obtain ⟨u,a,L,p,w,h⟩ := exists_clocks hg hp hf
  exact ⟨u,a,L,p,w,h,shape h,floor h hf,
    fun _ _ => Oblique.Clock.reads_iff.symm.trans h.motion.read_iff,fun _ _ => allowed h⟩

end LangtonsAnt.SignTrace.Onset
