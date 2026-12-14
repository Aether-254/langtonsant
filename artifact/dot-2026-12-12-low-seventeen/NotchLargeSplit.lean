import NotchLargeMachine

/-!
## Splitting long reductions at the first unresolved read

A shard is the same Boolean scan started from one full configuration.
The kernel checks both children, their exact first-fork states, and
the implication back to their parent.  Deterministic moves before the
fork use the same fuel as in the unsplit scan.
-/
namespace LangtonsAnt.LowBlack.WideNotch

structure Cursor where
  fuel : Nat
  x : Nat
  y : Nat
  dir : Direction
  mask : Nat
  known : Nat
  col : Nat
  row : Nat
  deriving DecidableEq

def checked (a b : Nat) (p : Cursor) :=
  scan a b p.fuel p.x p.y p.dir p.mask p.known p.col p.row

private def branch (a b : Nat) :
    Nat → Nat → Nat → Direction → Nat → Nat → Nat → Nat → Option (Cursor × Cursor)
  | 0,_,_,_,_,_,_,_ => none
  | t+1,x,y,d,m,k,r,s =>
    if x < a ∨ y < b then none
    else if x ≤ 33 ∧ y ≤ 33 ∧ x+y ≤ 58 then
      let i := x + 35*y
      let bit := 2^i
      let h := m.testBit i
      let e := turn h d
      if k.testBit i || !(permitted a r x && permitted b s y) then
        branch a b t (eastWest x e) (upDown y e) e (m ^^^ bit) k r s
      else
        let k' := k ||| bit
        let f := turn (!h) d
        some (⟨t,eastWest x e,upDown y e,e,m ^^^ bit,k',r,s⟩,
          ⟨t,eastWest x f,upDown y f,f,m,k',choose a r x,choose b s y⟩)
    else none

def splitAtRead (a b : Nat) (u : Cursor) :=
  branch a b u.fuel u.x u.y u.dir u.mask u.known u.col u.row

private theorem assemble {a b t x y m k r s : Nat} {d : Direction} {u v : Cursor}
    (hh : branch a b t x y d m k r s = some (u,v))
    (hu : checked a b u = true) (hv : checked a b v = true) :
    scan a b t x y d m k r s = true := by
  induction t generalizing x y d m k r s with
  | zero => simp [branch] at hh
  | succ t ih =>
    by_cases h₀ : x < a ∨ y < b
    · simp [scan,h₀]
    by_cases h₁ : x ≤ 33 ∧ y ≤ 33 ∧ x+y ≤ 58
    · rw [branch,ite_eq_right h₀,ite_eq_left h₁] at hh
      rw [scan,ite_eq_right h₀,ite_eq_left h₁]
      dsimp only at hh ⊢
      split at hh
      · rename_i he
        rw [ite_eq_left he]
        exact ih hh
      · rename_i he
        rw [ite_eq_right he,Bool.and_eq_true]
        have hn := Option.some.inj hh
        have hl := congrArg Prod.fst hn
        have hr := congrArg Prod.snd hn
        dsimp only at hl hr
        rw [← hl] at hu
        rw [← hr] at hv
        exact ⟨hu,hv⟩
    · simp [branch,h₀,h₁] at hh

theorem join {a b : Nat} {u v w : Cursor}
    (h : splitAtRead a b u = some (v,w))
    (hv : checked a b v = true) (hw : checked a b w = true) : checked a b u = true :=
  assemble h hv hw

end LangtonsAnt.LowBlack.WideNotch
