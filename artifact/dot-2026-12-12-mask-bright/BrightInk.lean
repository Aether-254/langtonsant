import BrightCost

/-!
# Each newly white input slot also saves one entry in the uniform seed-ink bound
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

open Corner.Tip Span

def staged (p a : Nat) (hs xs : List Nat) (r : Nat) :=
  pack id (fill hs (free (Causal.holesAll p a) xs) r)

def discount (p a : Nat) (hs xs : List Nat) :=
  ((free (Causal.holesAll p a) xs).filter (fun i => hs.contains i)).length

theorem stage_step (p a i : Nat) (hs xs : List Nat) (d : Direction) (r : Nat) :
    let n := staged p a hs (i::xs) r
    ∃ u, Causal.discard p a i n=staged p a hs xs u ∧
      (i∈holes p a ∨ (i∉Causal.holesAll p a ∧ i∈hs) → Causal.choose p a d i n=false) := by
  dsimp only
  by_cases hh : i∈Causal.holesAll p a
  · have he : staged p a hs (i::xs) r=staged p a hs xs r := by
      rw [staged,free,List.filter_cons_of_neg (by simp [hh])];rfl
    refine ⟨r,by rw [Causal.discard,ite_eq_left hh,he],?_⟩
    rintro (hi|⟨he',_⟩)
    · rw [Causal.choose,ite_eq_left hi]
    contradiction
  have he : free (Causal.holesAll p a) (i::xs)=i::free (Causal.holesAll p a) xs := by
    rw [free,List.filter_cons_of_pos (by simp [hh])];rfl
  have hx : i∉holes p a ∧ i∉Causal.extras p a := by simpa [Causal.holesAll] using hh
  rw [Causal.discard,ite_eq_right hh,staged,he,fill,Causal.choose,ite_eq_right hx.1,ite_eq_right hx.2]
  by_cases hi : i∈hs
  · rw [ite_eq_left hi,pack]
    simp only [id,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact ⟨r,by rw [staged,Nat.mul_div_cancel_left _ (by decide)],by simp⟩
  refine ⟨r/2,?_,by simp [hi,hx.1]⟩
  rw [ite_eq_right hi,pack,staged]
  split <;> omega

theorem budget_step {p a i : Nat} {hs : List Nat} {b : Bool}
    (hw : i∈holes p a ∨ (i∉Causal.holesAll p a ∧ i∈hs) → b=false) (xs : List Nat) :
    (if b then 1 else 0)+discount p a hs (i::xs)+(free (holes p a) xs).length ≤
      discount p a hs xs+(free (holes p a) (i::xs)).length := by
  by_cases hh : i∈holes p a <;> by_cases ht : i∈Causal.extras p a <;>
    by_cases hi : i∈hs <;> cases b <;>
    simp [discount,free,Causal.holesAll,hh,ht,hi] at hw ⊢ <;> omega

theorem staged_ink (z : Point) (d : Direction) (p a : Nat) (hs xs : List Nat) (r : Nat) :
    (write z d (Causal.restore p a d xs (staged p a hs xs r))).length+
      discount p a hs xs≤(free (holes p a) xs).length := by
  induction xs generalizing z d r with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    let b := Causal.choose p a d i (staged p a hs (i::xs) r)
    obtain ⟨u,hu,hw⟩ := stage_step p a i hs xs d r
    rw [Causal.restore,hu]
    apply Nat.le_trans (Nat.add_le_add_right (write_tick _ _ _ _) _)
    have hc := ih (move z (turn b d)) (turn b d) u
    have hb := budget_step hw xs
    unfold b at hc
    omega

theorem ink (m : List Bool) (z : Nat) :
    let p := half m.length
    let a := fee m
    (seed p a (decode m z)).black.length+saving m≤width p a := by
  let p := half m.length
  let a := fee m
  change (seed p a (Causal.expand p a (insert m z))).black.length+saving m≤width p a
  unfold seed
  rw [Causal.expand_bits,←positions_size]
  exact staged_ink _ _ _ _ (fixed m) _ z

theorem scan_ink {l : List Bool} {r k : Nat} (h : (r,k)∈book.scan l) :
    let m := shrink l
    let p := half m.length
    (seed p (fee m) r).black.length+saving m≤width p (fee m) := by
  obtain ⟨z,_,rfl⟩ := (book.witness h).2.2.1
  exact ink _ z

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.stage_step
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.budget_step
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.staged_ink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.ink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.scan_ink
