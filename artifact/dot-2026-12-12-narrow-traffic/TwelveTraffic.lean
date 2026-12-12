import ElevenCertified
import ShortTraffic

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay
open Oblique.Eleven

private theorem counts_eq (X : Int) (s : State) (N : Nat) :
    Oblique.Eleven.entries X s N=(eastEntries X s N).length := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Oblique.Eleven.entries_next,ih]
    simp only [eastEntries,List.range_succ,List.filter_append,List.length_append]
    split <;> simp_all

theorem phase_at_least_twelve {s : State} {P : Nat} {y B : Int}
    (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hf : FiniteSupport s.board) (q : Bool)
    (hs : ∀ t, B≤rank q (run s t).pos ∧ rank q (run s t).pos≤B+32) (c : Int) :
    12≤(cutPhases s P c true).length := by
  obtain ⟨Z,hZ,hw⟩ := Oblique.Eleven.fresh hf
  let K := max Z (s.pos.1+(P:Int)+2)
  let X := K+(c-K)%3
  have hZX : Z≤X := by simp only [X,K];omega
  have hx : s.pos.1+(P:Int)+2≤X := by simp only [X,K];omega
  have hres : X%3=c%3 := by simp only [X];omega
  obtain ⟨U,hU⟩ := cut_histogram (d:=true) (X:=X) h hp (by
    intro i hi
    have ht := x_le_xstart_add_time s (i+1)
    change (run s (i+1)).pos.1≤X
    omega)
  have hpos : 0<linearForm 1 0 (3,y) := by simp [linearForm]
  obtain ⟨V,_,hV⟩ := Wake.forward_escape h hp hpos X
  let N := U+V
  have hlate (t : Nat) (ht : N≤t) : X≤(run s t).pos.1 := by
    have ht' := hV t (by unfold N at ht;omega)
    simp only [linearForm,Int.one_mul,Int.zero_mul,Int.add_zero] at ht'
    omega
  have hmin := twelve (s:=s) q hs (show s.pos.1<X by omega)
    (fun p hp=>hw p (by omega)) hlate
  rw [counts_eq,east_is_times,hU N (by unfold N;omega)] at hmin
  simpa only [cutPhases,hres] using hmin

/-- Every cut residue is completely saturated in the first possible
period of a three-column drift in these narrow oblique ranks. -/
theorem phase_twelve_at_138 {s : State} {y B : Int}
    (h : HighwayFrom s 0 138 (3,y)) (hf : FiniteSupport s.board) (q : Bool)
    (hs : ∀ t, B≤rank q (run s t).pos ∧ rank q (run s t).pos≤B+32) (c : Int) :
    (cutPhases s 138 c true).length=12 := by
  have h₀ := phase_at_least_twelve h (by decide) hf q hs c
  have h₁ := phase_at_least_twelve h (by decide) hf q hs (c+1)
  have h₂ := phase_at_least_twelve h (by decide) hf q hs (c+2)
  have hsum := four_mul_phase_mass h c
  omega

def narrowProfiles (P : Nat) : List (Nat × Nat × Nat) :=
  if P=138 then [(12,12,12)] else if P=142 then [(12,12,13)]
  else [(12,12,14),(12,13,13)]

theorem narrow_phase_profiles {s : State} {P : Nat} {y B : Int}
    (h : HighwayFrom s 0 P (3,y)) (hp : 0<P) (hP : P<148)
    (hf : FiniteSupport s.board) (q : Bool)
    (hs : ∀ t, B≤rank q (run s t).pos ∧ rank q (run s t).pos≤B+32) (c : Int) :
    (P=138 ∨ P=142 ∨ P=146) ∧
    ∃ x∈narrowProfiles P, cyclic x (cutPhases s P c true).length
      (cutPhases s P (c+1) true).length (cutPhases s P (c+2) true).length := by
  have h₀ := phase_at_least_twelve h hp hf q hs c
  have h₁ := phase_at_least_twelve h hp hf q hs (c+1)
  have h₂ := phase_at_least_twelve h hp hf q hs (c+2)
  have hsum := four_mul_phase_mass h c
  have hcases : P=138 ∨ P=142 ∨ P=146 := by omega
  refine ⟨hcases,?_⟩
  rcases hcases with rfl|rfl|rfl <;> simp [narrowProfiles,cyclic] <;> omega

#print axioms phase_at_least_twelve
#print axioms phase_twelve_at_138
#print axioms narrow_phase_profiles

end LangtonsAnt.FreshPieces
