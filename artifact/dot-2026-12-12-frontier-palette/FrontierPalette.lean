import PaletteRates
import GapDetector

/-!
# Singleton frontier charges from the eighteen-column detector

Neither a periodicity hypothesis nor a conjectural span-fourteen
classification is used anywhere in this file. All constants here use
the proved, asymmetric two-sided test from GapDetector.
-/
namespace LangtonsAnt.Palette
open Oblique DiagonalStrip
set_option maxHeartbeats 0

variable {s : State} {B X d : Int} {n N T : Nat}

/-- No strip hypothesis: a nonstandard passage has a pair of visits
at least fourteen apart in weight, in the two prescribed windows. -/
theorem road (ns : ¬EventuallyStandard s) (start : s.pos.1<X-5)
    (fresh : ∀ p : Point, X-5≤p.1 → s.board p=false) : Road s n X := by
  intro Y hy reach
  obtain ⟨m,hm,hp,_⟩ := Gap.first_edge (s:=s) (X:=Y) (N:=n) (by omega) reach
  apply separation ⟨m,hm,hp⟩
  intro Z hz lo high
  obtain ⟨j,_,hj⟩ := Gap.finite (s:=s) (X:=Y) (N:=n) (by omega)
    (fun p h => fresh p (by omega)) hz lo high reach
  obtain ⟨t,ht⟩ := Subband.embedded_standard hj
  exact ns ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,WidthTen.standard_of_suffix ht⟩

/-- The two singleton conclusion is valid even after a retreat. It
requires the final head to lie outside the full expanded window,
whereas the counting result below has no such restriction. -/
theorem pair (ns : ¬EventuallyStandard s) (hd : 0≤d)
    (hn : n≤N) (reach : X+17≤(run s n).pos.1)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14+d)
    (start : s.pos.1<X-6-d) (fresh : ∀ p : Point, X-6-d≤p.1 → s.board p=false)
    (stop : (run s N).pos.1<X-6-d ∨ X+17+d<(run s N).pos.1) :
    ∃ l r, Pair s N X B d l r := by
  have h : Road s n X := road ns (by omega) (fun p e => fresh p (by omega))
  exact corners (h X (by omega) reach) hn band start (fun p e _ => fresh p e) stop

/-- At span sixteen the low and high marks lie in twenty-column
windows and have only four possible height pairs (three if aligned). -/
theorem pair16 (ns : ¬EventuallyStandard s) (hn : n≤N)
    (reach : X+17≤(run s n).pos.1)
    (band : ∀ i≤N, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16)
    (start : s.pos.1<X-8) (fresh : ∀ p : Point, X-8≤p.1 → s.board p=false)
    (stop : (run s N).pos.1<X-8 ∨ X+19<(run s N).pos.1) :
    ∃ l r, Pair s N X B 2 l r := by
  apply pair ns (by omega) hn reach _ (by omega) (fun p e => fresh p (by omega)) (by omega)
  intro i hi
  have h := band i hi
  omega

/-- For every fresh enough X, simultaneously for every earlier record
n and every observation N≥n. The cover is of *singleton* marks only
in a narrow segment of the six outer heights. -/
theorem highwater16 (ns : ¬EventuallyStandard s) (hf : FiniteSupport s.board)
    (band : ∀ i≥T, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16) :
    ∃ A : Int, ∀ X≥A, ∀ n N : Nat, n≤N → ∀ ps : List Point,
      Cover16 (run s T) N X B ((run s (T+n)).pos.1+2) ps →
      (run s (T+n)).pos.1 < X+17+20*((ps.length+1)/2 : Nat) := by
  obtain ⟨A,hA,white⟩ := fresh_east_cut (finiteSupport_run s hf T)
  have no : ¬EventuallyStandard (run s T) := by
    rintro ⟨j,v,hv,h⟩
    exact ns ⟨T+j,v,hv,WidthTen.standard_of_suffix h⟩
  refine ⟨A+8,?_⟩
  intro X hX n N hn ps cover
  rw [run_add] at cover ⊢
  have across : Road (run s T) n X := road no (by omega) (fun p e => white p (by omega))
  refine rate16 across hn ?_ (by omega) (fun p e => white p (by omega)) cover
  intro i _
  rw [←run_add]
  exact band _ (by omega)

#print axioms road
#print axioms pair
#print axioms pair16
#print axioms highwater16
end LangtonsAnt.Palette
