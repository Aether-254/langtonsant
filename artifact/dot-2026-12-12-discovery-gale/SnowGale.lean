import SnowCape

/-!
# Which start times already satisfy the eventual volume bound?

A contact at time N turns the global upper bound into an exact
test for all starts T up to N. Necessity uses n=N−T. Sufficiency
uses the same global bound at T+n, even when this exceeds N.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Gale
open Ink Survey Rail Cape

def Good (s : State) (T : Nat) : Prop :=
  ∀ n, 5*(reach s (T+n)-reach s T)≤3*n+11

def Settled (s : State) (M : Nat) : Prop := ∀ T, M≤T → Good s T

variable {s : State} {ps : List Point} {B N T M j r : Nat}

theorem from_contact (hc : ∀ p, s.board p=true → p∈ps)
    (he : 5*reach s N=3*N+6*ps.length+11) (ht : T≤N) :
    Good s T ↔ 3*T+6*ps.length≤5*reach s T := by
  constructor
  · intro h
    have hn := h (N-T)
    rw [Nat.add_sub_of_le ht] at hn
    omega
  intro h n
  have := Hail.finite hc (T+n)
  omega

theorem criterion (ht : T≤8*B+13) :
    Good (evenLine B).toState T ↔ 3*T+6*B≤5*reach (evenLine B).toState T := by
  obtain ⟨_,hb,hv,_⟩ := contact B
  have hc : ∀ p, (evenLine B).toState.board p=true → p∈(evenLine B).black :=
    fun _ h => of_decide_eq_true h
  have he : 5*reach (evenLine B).toState (8*B+13)=3*(8*B+13)+6*(evenLine B).black.length+11 :=
    by omega
  rw [from_contact hc he ht,hb]

theorem opening (B : Nat) :
    reach (evenLine B).toState 4=4 ∧ reach (evenLine B).toState 5=4 := by
  obtain ⟨hr,hv⟩ := ready (Nat.zero_le B)
  change reach (evenLine B).toState 8=7 at hv
  have hr₄ : readColor (evenLine B).toState 4=true := by
    obtain ⟨u,hu,h⟩ := hr.cue
    change u+4=8 at hu
    have he := h 0 (by decide)
    rw [read_add,show u+0=4 by omega] at he
    exact Option.some.inj he.symm
  have hf : Survey.fresh (evenLine B).toState 4=false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hb := (fresh_iff.mp he).ink.symm.trans hr₄
    obtain ⟨l,_,hl⟩ := on_line.mp hb
    have hp := hr.band 4 (by decide)
    rw [←hl] at hp
    unfold Cleared at hp
    omega
  have h₅ : reach (evenLine B).toState 5=reach (evenLine B).toState 4 := by
    unfold reach
    rw [show 5=4+1 by rfl,advance,hf] <;> rfl
  have := Winding.size (evenLine B).toState 4
  have := Harbor.truncate (evenLine B).toState 5 8
  omega

theorem early (ht : T≤8) :
    reach (evenLine B).toState T=if T≤4 then T else T-1 := by
  obtain ⟨h₄,h₅⟩ := opening B
  have := Winding.size (evenLine B).toState T
  have := Harbor.truncate (evenLine B).toState T 4
  have := Harbor.truncate (evenLine B).toState 5 T
  have := Harbor.truncate (evenLine B).toState T 8
  have hh : reach (evenLine B).toState 8=7 := (ready (Nat.zero_le B)).2
  split <;> omega

theorem travel (hj : j≤B) (hr : r≤8) (ht : 8*j+8+r≤8*B+13) :
    reach (evenLine B).toState (8*j+8+r)=6*j+7+(r-2) := by
  have h₀ := (ready hj).2
  obtain ⟨h₂,h₅,_⟩ := block hj
  have := Harbor.truncate (evenLine B).toState (8*j+8+r) (8*j+8)
  have := Harbor.truncate (evenLine B).toState (8*j+10) (8*j+8+r)
  have := Harbor.truncate (evenLine B).toState (8*j+8+r) (8*j+13)
  by_cases h : r≤5
  · omega
  have h₈ := (ready (show j+1≤B by omega)).2
  have := Harbor.truncate (evenLine B).toState (8*j+8+r) (8*(j+1)+8)
  omega

#print axioms from_contact
#print axioms criterion
#print axioms opening
#print axioms early
#print axioms travel
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Gale

/-!
# From the contact through every later time

After the last settled pose, the head at the origin and every
initial mark have been queried at positive times. Hence the
late-window argument has no remaining exceptional black reads.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Gale
open Ink Survey Rail Cape

variable {B T M : Nat}

theorem safe (ht : 8*B+8<T) : Late.Safe (evenLine B).toState T := by
  intro h
  apply Classical.byContradiction
  intro hn
  have first : First (evenLine B).toState T := by
    intro j hj hp
    cases j with
    | zero =>
      have he : (run (evenLine B).toState 8).pos=(evenLine B).toState.pos :=
        (ready (Nat.zero_le B)).1.pose.1
      exact hn ⟨7,by omega,he.trans hp⟩
    | succ t => exact hn ⟨t,hj,hp⟩
  obtain ⟨j,hj,he⟩ := on_line.mp (first.ink.symm.trans h)
  have hx := (block (Nat.le_of_lt hj)).2.2.1
  rw [show -2*(j:Int)-2=0-2*(j:Int)-2 by omega] at hx
  exact first _ (by omega : 8*j+12<T) (hx.trans he)

theorem late_start (ht : 8*B+8<T) : Good (evenLine B).toState T :=
  Hail.later (fun _ hi => safe (Nat.lt_of_lt_of_le ht hi))

theorem fails_by_one (hb : 0<B) :
    5*(reach (evenLine B).toState (8*B+2+11)-reach (evenLine B).toState (8*B+2))
      =3*11+11+1 := by
  have he := (contact B).2.2.1
  have hx := (block (show B-1≤B by omega)).1
  rw [show 8*(B-1)+10=8*B+2 by omega] at hx
  rw [show 8*B+2+11=8*B+13 by omega,he,hx]
  omega

theorem starts (B T : Nat) :
    Good (evenLine B).toState T ↔
      B=0 ∨ (B=1 ∧ (T=3 ∨ T=4)) ∨ (8*B≤T+2 ∧ T≠8*B+2) := by
  by_cases hl : 8*B+8<T
  · exact iff_of_true (late_start hl) (by omega)
  rw [criterion (by omega)]
  by_cases ht : T≤8
  · rw [early ht]
    split <;> omega
  let j := (T-8)/8
  let r := (T-8)%8
  have he : T=8*j+8+r := by unfold j r;omega
  have hv := travel (show j≤B by unfold j;omega)
    (show r≤8 by unfold r;omega) (by omega)
  rw [←he] at hv
  omega

theorem cutoff (B M : Nat) :
    Settled (evenLine B).toState M ↔ B=0 ∨ 8*B+3≤M := by
  constructor
  · intro h
    by_cases hb : B=0
    · exact Or.inl hb
    right
    apply Nat.le_of_not_gt
    intro hm
    have hf := h (8*B+2) (by omega) 11
    have := fails_by_one (Nat.pos_of_ne_zero hb)
    omega
  intro h T ht
  rw [starts]
  omega

theorem no_uniform (M : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=M+1 ∧ ¬Settled f.toState M := by
  obtain ⟨hd,hb,_⟩ := contact (M+1)
  exact ⟨evenLine (M+1),hd,hb,by rw [cutoff];omega⟩

#print axioms safe
#print axioms late_start
#print axioms fails_by_one
#print axioms starts
#print axioms cutoff
#print axioms no_uniform
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Gale
