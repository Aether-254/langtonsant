import FoldFilmRestore

/-!
# A fully finite local edge test

Do not ask whether the candidate arrival is the last. Require only
a finite terminal segment staying inside, its arrival pose, the list
of heights observed up to and including it, and real returns of the
two finite preparations. No board comparison appears in the test.
-/

namespace LangtonsAnt.FreshPieces.Fold

def ready (F : Nat) : State → List Int → Bool
  | _,[] => true
  | s,y::ys => decide ((returned F s).pos.1<0) &&
      ready F (launch (returned F s).board y) ys

def settled (F : Nat) (l : List Int) :=
  ready F (launch (fun _ => false) 0) l

def census (F : Nat) (l : List Int) (q : Nat) :=
  prior F l 1 ++ visits (seed F l) 1 (q+1)

def prospect (F : Nat) (l r : List Int) (d : Int) (q : Nat) :=
  let s := seed F l
  let t := run s q
  decide (0<F ∧ 0<q) && settled F l && settled F r &&
    (List.range q).all (fun j => decide (0≤(run s j).pos.1)) &&
    decide (t.pos.1=1 ∧ t.dir=.east) &&
    decide (census F l q=heights (d,r))

structure Patch (F n : Nat) (l r : List Int) (d : Int) (q : Nat) : Prop where
  fuel : 0<F
  duration : 0<q
  inside : ∀ j, j<q → 0≤(run (seed F l) j).pos.1
  copy : Mirrors 0 (n,d) (seed F r) (run (seed F l) q)
  ledger : ∀ Y : Int, 0≤Y →
    prior F l (Y+n) ++ visits (seed F l) (Y+n) q=(prior F r Y).map (·+d)

variable {s : State} {F q : Nat} {l r : List Int} {d : Int}

theorem ready_iff : ready F s l=true ↔ Ready F s l := by
  induction l generalizing s with
  | nil => simp [ready,Ready]
  | cons y ys ih =>
    rw [ready,Ready,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem settled_iff : settled F l=true ↔ Settled F l := ready_iff

theorem prospect_iff : prospect F l r d q=true ↔
    (0<F ∧ 0<q) ∧ Settled F l ∧ Settled F r ∧
    (∀ j, j<q → 0≤(run (seed F l) j).pos.1) ∧ Entry (run (seed F l) q) ∧
    census F l q=heights (d,r) := by
  simp only [prospect,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,settled_iff,Entry,and_assoc]

theorem prospect_patch (h : prospect F l r d q=true) :
    Patch F 1 l r d q := by
  obtain ⟨⟨hF,hq⟩,hl,hr,hi,ht,hc⟩ := prospect_iff.mp h
  rw [census,visits,stamp,ite_eq_left ⟨ht.2,ht.1⟩,←List.append_assoc] at hc
  have hh (Y : Int) (hy : 0≤Y) :
      Mirrors 0 (1,d) (seed F r) (run (seed F l) q) ∧
      prior F l (Y+1) ++ visits (seed F l) (Y+1) q=(prior F r Y).map (·+d) := by
    exact (Film.build hl hy q).blank ht hc hr
  exact ⟨hF,hq,hi,(hh 0 (by decide)).1,fun Y hy => (hh Y hy).2⟩

#print axioms prospect_iff
#print axioms prospect_patch

end LangtonsAnt.FreshPieces.Fold
