import LowFirstGuard

/-!
# A blank highway cannot be kept inside by perturbing one 3×3 corner

Work in a fixed 16×16 crop. The seed four periods before the experiment
is at (14,18): the certificate half-plane x+y ≤ 32 already covers the
whole crop. The 416-step stencil is computed once. The decision tree
branches only at first reads inside the perturbed square, storing the
result after the flip. Leaving through the top or right of the crop is
a failure, not an escape witness.
-/
namespace LangtonsAnt.LowBlack.Notch

def Inside (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 < 16 ∧ 0 ≤ p.2 ∧ p.2 < 16
def Near (c p : Point) : Prop := p.1 ≤ c.1+2 ∧ p.2 ≤ c.2+2
def Corner (c : Point) : Prop :=
  0 ≤ c.1 ∧ c.1 ≤ 4 ∧ 0 ≤ c.2 ∧ c.2 ≤ 4 ∧ (c.1 ≤ 1 ∨ c.2 ≤ 1)

private instance (p : Point) : Decidable (Inside p) := by unfold Inside;infer_instance
private instance (c p : Point) : Decidable (Near c p) := by unfold Near;infer_instance
private instance (c : Point) : Decidable (Corner c) := by unfold Corner;infer_instance
private instance (c p : Point) : Decidable (NorthEast c p) := by unfold NorthEast;infer_instance

private def idx (p : Point) := p.1.toNat + 16*p.2.toNat
private def stencil : List Point → Nat
  | [] => 0
  | p::ps => if Inside p then 2^idx p ||| stencil ps else stencil ps

private def field : Nat :=
  64228817902104306313209129995236114521018149630030684618610224292979781140480

private def sample : FiniteState := (highwaySeed.translate (14,18)).run 416

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem stencil_check :
    stencil sample.black = field ∧ sample.pos = (6,10) ∧ sample.dir = .north := by
  decide +kernel

private def known (c p : Point) (k : Nat) := ¬ Near c p ∨ k.testBit (idx p) = true
private instance (c p : Point) (k : Nat) : Decidable (known c p k) := by
  unfold known;infer_instance

private def paint (m i : Nat) (b : Bool) :=
  if m.testBit i = b then m ^^^ 2^i else m

private def test (c : Point) : Nat → Point → Direction → Nat → Nat → Bool
  | 0,p,_,_,_ => !decide (NorthEast c p)
  | n+1,p,d,m,k =>
    if ¬ NorthEast c p then true
    else if Inside p then
      let f := fun b =>
        let e := turn b d
        test c n (move p e) e (paint m (idx p) b) (k ||| 2^idx p)
      if known c p k then f (m.testBit (idx p)) else f false && f true
    else false

private def inspect (c : Point) : Bool :=
  if Corner c then test c 268 (6,10) .north field 0 else true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem check0 : ∀ y : Fin 5, inspect (0,y.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem check1 : ∀ y : Fin 5, inspect (1,y.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem check2 : ∀ y : Fin 5, inspect (2,y.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem check3 : ∀ y : Fin 5, inspect (3,y.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem check4 : ∀ y : Fin 5, inspect (4,y.val) = true := by decide +kernel

private theorem entry_test {c : Point} (hc : Corner c) :
    test c 268 (6,10) .north field 0 = true := by
  have hy : ↑c.2.toNat = c.2 := by unfold Corner at hc;omega
  let y : Fin 5 := ⟨c.2.toNat,by unfold Corner at hc;omega⟩
  have he : ↑y.val = c.2 := hy
  have h : inspect c = true := by
    have hh : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 := by
      unfold Corner at hc;omega
    rw [show c = (c.1,↑y.val) by rw [he]]
    rcases hh with h | h | h | h | h <;> rw [h]
    · exact check0 y
    · exact check1 y
    · exact check2 y
    · exact check3 y
    · exact check4 y
  simpa only [inspect,ite_eq_left hc] using h

private theorem idx_inj {p q : Point} (hp : Inside p) (hq : Inside q)
    (he : idx p = idx q) : p = q := by
  unfold idx at he
  unfold Inside at hp hq
  apply Prod.ext <;> omega

private theorem stencil_mem (ps : List Point) {p : Point} (hp : Inside p) :
    (stencil ps).testBit (idx p) = true ↔ p ∈ ps := by
  induction ps with
  | nil => simp [stencil]
  | cons q ps ih =>
    rw [stencil,List.mem_cons]
    by_cases hq : Inside q
    · rw [ite_eq_left hq,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
        decide_eq_true_eq,ih]
      constructor
      · rintro (h|h)
        · exact .inl (idx_inj hq hp h).symm
        · exact .inr h
      · rintro (rfl|h)
        · exact .inl rfl
        · exact .inr h
    · have hn : p ≠ q := fun h => hq (h ▸ hp)
      simp only [ite_eq_right hq,ih,hn,false_or]

private def Fits (c : Point) (u : State) (m k : Nat) : Prop :=
  ∀ p, Inside p → known c p k → u.board p = m.testBit (idx p)

private theorem fits_step {c : Point} {u : State} {m k : Nat}
    (hf : Fits c u m k) (hp : Inside u.pos) :
    Fits c (step u) (paint m (idx u.pos) (u.board u.pos)) (k ||| 2^idx u.pos) := by
  intro p hi hk
  change flip u.board u.pos p = _
  by_cases he : p = u.pos
  · subst p
    unfold paint
    split
    · rename_i he
      rw [Nat.testBit_xor,Nat.testBit_two_pow,he]
      simp
    · rename_i he
      simp
      revert he
      cases m.testBit (idx u.pos) <;> cases u.board u.pos <;> decide
  · have hn : idx u.pos ≠ idx p := fun h => he (idx_inj hp hi h).symm
    have ha : known c p k := by
      simpa [known,Nat.testBit_or,Nat.testBit_two_pow,hn] using hk
    rw [flip_other _ he,hf _ hi ha]
    unfold paint
    split
    · simp [Nat.testBit_xor,hn]
    · rfl

private theorem escape {c : Point} {u : State} {n m k : Nat}
    (hf : Fits c u m k) (ht : test c n u.pos u.dir m k = true) :
    ∃ t ≤ n, ¬ NorthEast c (run u t).pos := by
  induction n generalizing u m k with
  | zero =>
    exact ⟨0,Nat.le_refl _,by simpa [test] using ht⟩
  | succ n ih =>
    by_cases hb : NorthEast c u.pos
    · rw [test,ite_eq_right (fun h => h hb)] at ht
      by_cases hi : Inside u.pos
      · let b := u.board u.pos
        let f := fun a =>
          let e := turn a u.dir
          test c n (move u.pos e) e (paint m (idx u.pos) a) (k ||| 2^idx u.pos)
        rw [ite_eq_left hi] at ht
        change (if known c u.pos k then f (m.testBit (idx u.pos)) else f false && f true) = true at ht
        have hs : f b = true := by
          by_cases hk : known c u.pos k
          · rw [ite_eq_left hk,← hf _ hi hk] at ht
            exact ht
          · rw [ite_eq_right hk,Bool.and_eq_true] at ht
            cases b
            · exact ht.1
            · exact ht.2
        obtain ⟨t,h₁,h₂⟩ := ih (fits_step hf hi) hs
        refine ⟨1+t,by omega,?_⟩
        rw [run_add]
        exact h₂
      · simp [hi] at ht
    · exact ⟨0,by omega,hb⟩

theorem notch_mask {u : State} {c : Point} (hc : Corner c)
    (hp : u.pos = (6,10)) (hd : u.dir = .north)
    (hu : ∀ p, Inside p → ¬ Near c p → u.board p = (run (translate (14,18) highwaySeed.toState) 416).board p) :
    ∃ t ≤ 268, ¬ NorthEast c (run u t).pos := by
  have hf : Fits c u field 0 := by
    intro p hi hk
    have hn : ¬ Near c p := by simpa [known] using hk
    rw [hu p hi hn,← FiniteState.toState_translate,← FiniteState.toState_run,← stencil_check.1]
    change decide (p ∈ sample.black) = _
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,stencil_mem _ hi])
  exact escape hf (by rw [hp,hd];exact entry_test hc)

end LangtonsAnt.LowBlack.Notch

