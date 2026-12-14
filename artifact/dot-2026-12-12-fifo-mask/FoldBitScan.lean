import FoldBitPrep

/-!
# One bit-backed deterministic column observation

The terminal walk records the last east arrival into x=1, the full
ordered list, and survival through the chosen horizon. None of these
computations unfolds a function-valued history of board toggles.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code
open EastExcursionReplay

structure View where
  ant : Ant
  hits : List Int
  last : Nat
  safe : Bool

def watch (c : Ant) : Nat → View
  | 0 => ⟨c,mark c,0,decide (0≤c.pos.1)⟩
  | n+1 =>
    let a := watch c n
    let z := tick a.ant
    ⟨z,a.hits ++ mark z,
      if a.ant.pos.1<1 ∧ 1≤z.pos.1 then n+1 else a.last,
      a.safe && decide (0≤z.pos.1)⟩

def lag (xs : List Nat) :=
  match xs.getLast? with
  | none => 0
  | some a => a+1

theorem watch_spec (c : Ant) (n : Nat) :
    unpack (watch c n).ant=run (unpack c) n ∧
    (watch c n).hits=visits (unpack c) 1 (n+1) ∧
    (watch c n).last=lag (eastEntries 1 (unpack c) n) ∧
    ((watch c n).safe=true ↔ ∀ j, j≤n → 0≤(run (unpack c) j).pos.1) := by
  induction n with
  | zero =>
    refine ⟨rfl,rfl,rfl,?_⟩
    simp [watch,unpack]
  | succ n ih =>
    obtain ⟨ha,hh,hl,hs⟩ := ih
    have he : unpack (tick (watch c n).ant)=run (unpack c) (n+1) := by
      rw [unpack_tick,ha];rfl
    have hx : (watch c n).ant.pos.1=(run (unpack c) n).pos.1 :=
      congrArg (fun s : State => s.pos.1) ha
    have hz : (tick (watch c n).ant).pos.1=(run (unpack c) (n+1)).pos.1 :=
      congrArg (fun s : State => s.pos.1) he
    have hm : mark (tick (watch c n).ant)=stamp (run (unpack c) (n+1)) 1 := by
      rw [←he];rfl
    rw [watch]
    dsimp only
    refine ⟨he,?_,?_,?_⟩
    · rw [visits,hh,hm]
    · rw [hx,hz]
      by_cases hc : Crossing 1 (unpack c) n
      · rw [ite_eq_left ⟨Int.lt_of_not_ge hc.1,hc.2⟩,entries_enter hc,lag,List.getLast?_concat]
      rw [ite_eq_right (fun h => hc ⟨Int.not_le_of_gt h.1,h.2⟩),entries_skip hc,hl]
    · rw [Bool.and_eq_true,hs,decide_eq_true_eq,hz]
      constructor
      · rintro ⟨hw,hz⟩ j hj
        by_cases hc : j=n+1
        · rwa [hc]
        exact hw j (by omega)
      exact fun h => ⟨fun j hj => h j (by omega),h _ (Nat.le_refl _)⟩

def observe (B : Nat) (l : List Int) : ColumnCursor :=
  let a := plant B l
  let w := watch a.ant B
  let xs := a.hits ++ w.hits
  let y := xs.headD 0
  ⟨xs.tail.map (·-y),y,w.last,a.ok && w.safe && decide (0<w.last)⟩

theorem observe_eq (B : Nat) (l : List Int) :
    observe B l=⟨advance B l,rise B l,delay B l,live B l⟩ := by
  obtain ⟨ha,hh,ho⟩ := plant_spec B l
  obtain ⟨_,hv,hl,hs⟩ := watch_spec (plant B l).ant B
  rw [ha] at hv hl hs
  have hd : (watch (plant B l).ant B).last=delay B l := hl
  have hg : (watch (plant B l).ant B).safe=decide (0≤(returned B (seed B l)).pos.1) :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,no_return_iff];exact hs)
  simp only [observe,advance,rise,output,live,ho,hg,hd,hh,hv]

#print axioms watch_spec
#print axioms observe_eq

end LangtonsAnt.FreshPieces.Fold.Code
