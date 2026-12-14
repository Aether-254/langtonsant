import FoldBitWalk

/-!
# Bit-backed preparation, with its ordered ledger

A single pass through each nonterminal launch computes the stopped
board and the arrival list. A timeout is recorded, never silently
counted as a return.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

def mark (c : Ant) : List Int :=
  if c.dir=.east ∧ c.pos.1=1 then [c.pos.2] else []

structure Stop where
  ant : Ant
  hits : List Int

def back : Nat → Ant → Stop
  | 0,c => ⟨c,[]⟩
  | B+1,c =>
    if c.pos.1<0 then ⟨c,[]⟩ else
    let r := back B (tick c)
    ⟨r.ant,mark c ++ r.hits⟩

structure Prep where
  ant : Ant
  hits : List Int
  ok : Bool

def build (B : Nat) : Ant → List Int → Prep
  | c,[] => ⟨c,[],true⟩
  | c,y::ys =>
    let r := back B c
    let t := build B (start r.ant.mask y) ys
    ⟨t.ant,r.hits ++ t.hits,decide (r.ant.pos.1<0) && t.ok⟩

def plant (B : Nat) (l : List Int) := build B (start 0 0) l

private theorem hits_step (c : Ant) (n : Nat) :
    visits (unpack c) 1 (n+1) = mark c ++ visits (unpack (tick c)) 1 n := by
  rw [Nat.add_comm,visits_add,visits,visits,unpack_tick,List.nil_append]
  rfl

theorem back_spec (B : Nat) (c : Ant) :
    unpack (back B c).ant=returned B (unpack c) ∧
    (back B c).hits=visits (unpack c) 1 (duration B (unpack c)) := by
  induction B generalizing c with
  | zero => exact ⟨rfl,rfl⟩
  | succ B ih =>
    rw [back,returned,duration]
    by_cases hx : c.pos.1<0
    · simp only [unpack,hx,ite_true,visits,true_and]
    have hw : ¬(unpack c).pos.1<0 := hx
    rw [ite_eq_right hx,ite_eq_right hw,ite_eq_right hw]
    dsimp only
    obtain ⟨ha,hh⟩ := ih (tick c)
    rw [ha,hh,hits_step,←unpack_tick]
    exact ⟨rfl,rfl⟩

theorem build_spec (B : Nat) (c : Ant) (l : List Int) :
    unpack (build B c l).ant=rebuild B (unpack c) l ∧
    (build B c l).hits=past B 1 (unpack c) l ∧
    (build B c l).ok=ready B (unpack c) l := by
  induction l generalizing c with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨ha,hh⟩ := back_spec B c
    have he : unpack (start (back B c).ant.mask y)=
        launch (returned B (unpack c)).board y := by rw [←ha];rfl
    obtain ⟨hs,hv,hr⟩ := ih (start (back B c).ant.mask y)
    rw [he] at hs hv hr
    rw [build,rebuild,past,ready]
    dsimp only
    rw [hs,hv,hr,hh,←ha]
    exact ⟨rfl,rfl,rfl⟩

theorem plant_spec (B : Nat) (l : List Int) :
    unpack (plant B l).ant=seed B l ∧ (plant B l).hits=prior B l 1 ∧
    (plant B l).ok=settled B l := by
  have h := build_spec B (start 0 0) l
  have hz : unpack (start 0 0)=launch (fun _ => false) 0 := by
    simp only [unpack,start,board_zero,launch]
  rw [hz] at h
  exact h

#print axioms back_spec
#print axioms build_spec
#print axioms plant_spec

end LangtonsAnt.FreshPieces.Fold.Code
