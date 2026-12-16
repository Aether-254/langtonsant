import QuietGuards

/-!
# Universal alternative for finite-support orbits

At least one signed coordinate is unbounded. If a finite-support
seed does not lay arbitrarily late scars, *every* unbounded side
has a ray of paired arbitrarily deep returns. In particular a
failure of black-population divergence has this property on the
original orbit, without discarding any initial ink.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Triad
open Scars (Scar)
open Loans (High axis sign Pair)
open BoardTrace (coord)

def interval (l u : Int) := (List.range (u-l+1).toNat).map (fun k : Nat => l+(k:Int))

theorem inside {l u v : Int} (hl : l≤v) (hu : v≤u) : v∈interval l u := by
  unfold interval
  exact List.mem_map.mpr ⟨(v-l).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem unbounded (s : State) : ∃ b up, High s b up := by
  apply Classical.byContradiction
  intro he
  have hb (b up : Bool) : ∃ R : Int, ∀ n, axis s b up n≤R := by
    apply Classical.byContradiction
    intro hn
    apply he
    refine ⟨b,up,?_⟩
    intro R
    apply Classical.byContradiction
    intro hu
    exact hn ⟨R,fun n => Int.le_of_not_gt (fun ht => hu ⟨n,ht⟩)⟩
  obtain ⟨E,he⟩ := hb false true
  obtain ⟨W,hw⟩ := hb false false
  obtain ⟨N,hn⟩ := hb true true
  obtain ⟨S,hs⟩ := hb true false
  obtain ⟨k,hk⟩ := escapes_finite_set s
    ((interval (-W) E).flatMap (fun x => (interval (-S) N).map (fun y => (x,y))))
  have a := he k
  have b := hw k
  have c := hn k
  have d := hs k
  simp only [axis,sign,coord,ite_true,Bool.false_eq_true,ite_false] at a b c d
  exact hk (List.mem_flatMap.mpr ⟨_,inside (by omega) a,
    List.mem_map.mpr ⟨_,inside (by omega) c,rfl⟩⟩)

def Many (s : State) (b up : Bool) :=
  ∃ R : Int, ∀ X, R<sign up X → ∃ r<4, ∀ A W, ∃ j l,
    Pair s b X j l ∧ j%4=r ∧ l%4=r ∧ A<j ∧ A<l ∧
      cacheMissBit s W j=true ∧ cacheMissBit s W l=true

variable {s : State} {b up : Bool}

theorem many (hs : FiniteSupport s.board) (hu : High s b up)
    (hn : ¬Scars.Frequent s) : Many s b up := by
  obtain ⟨R,hr⟩ := contrary hs hu hn
  exact ⟨R,fun X hx => Loans.fixed_misses (hr X hx)⟩

theorem every (hs : FiniteSupport s.board) (hn : ¬Scars.Growth s) :
    (∃ b up, High s b up) ∧ ∀ b up, High s b up → Many s b up :=
  ⟨unbounded s,fun _ _ hu => many hs hu (fun hh => hn (Scars.grows hh))⟩

theorem alternative (hs : FiniteSupport s.board) :
    (∀ A K, Scars.Stock s A K) ∨
    ((∃ b up, High s b up) ∧ ∀ b up, High s b up → Many s b up) := by
  by_cases h : Scars.Frequent s
  · exact Or.inl (Scars.stock h)
  exact Or.inr ⟨unbounded s,fun _ _ hu => many hs hu h⟩

theorem guarded (hs : FiniteSupport s.board)
    (hg : ∀ b up, ∀ R : Int, ∃ X, R<sign up X ∧ Rare s b X) :
    ∀ A K, Scars.Stock s A K := by
  obtain ⟨b,up,hu⟩ := unbounded s
  exact Scars.stock (frequent hs hu (hg b up))

end LangtonsAnt.BlackCountBound.Sluice.Triad
