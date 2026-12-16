import QuietScars

/-!
# Permanent black points without a named query

On a single board a point may be permanently black simply
because it was initially black and never queried. That loophole
does not affect the universal criterion: the covered canonical
seeds have no such points.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Scars
open Pigment.Ledger (Covered model)
open Pigment.Prism (tree)

def Anchor (s : State) (p : Point) := ∃ T, ∀ n≥T, (run s n).board p=true

def Pale (s : State) := ∀ p T, ∃ n≥T, (run s n).board p=false

variable {s : State} {f : FiniteState} {a j T : Nat} {p : Point}

theorem absent (ht : ∀ n≥T, (run s n).board p=true) :
    ∀ k≥T, (run s k).pos≠p := by
  intro k hk he
  have hh := ht (k+1) (by omega)
  rw [run_succ] at hh
  simp only [LangtonsAnt.step,he,flip_same,ht k hk,Bool.not_true] at hh
  contradiction

theorem last (hv : ∃ k, (run s k).pos=p)
    (hn : ∀ k≥T, (run s k).pos≠p) :
    ∃ j<T, (run s j).pos=p ∧ ∀ k, j<k → (run s k).pos≠p := by
  induction T with
  | zero =>
    obtain ⟨k,hk⟩ := hv
    exact False.elim (hn k (Nat.zero_le _) hk)
  | succ T ih =>
    by_cases h : (run s T).pos=p
    · exact ⟨T,Nat.lt_succ_self _,h,fun k hk => hn k hk⟩
    have hb : ∀ k≥T, (run s k).pos≠p := by
      intro k hk
      by_cases he : k=T
      · rwa [he]
      exact hn k (by omega)
    obtain ⟨j,hj,hp,he⟩ := ih hb
    exact ⟨j,by omega,hp,he⟩

theorem visited (h : Anchor s p) (hv : ∃ k, (run s k).pos=p) :
    ∃ j, Scar s j ∧ (run s j).pos=p := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨j,hj,rfl,hn⟩ := last hv (absent ht)
  have hu := TwoWay.untouched (W:=T-j-1) (fun k hk _ => hn k hk)
  rw [show j+(T-j-1)+1=T by omega,ht T (Nat.le_refl _)] at hu
  refine ⟨j,⟨?_,hn⟩,rfl⟩
  cases he : readColor s j <;> simp [he] at hu ⊢

theorem classify (s : State) (p : Point) :
    Anchor s p ↔
      (s.board p=true ∧ ∀ k, (run s k).pos≠p) ∨
      (∃ j, Scar s j ∧ (run s j).pos=p) := by
  constructor
  · intro h
    by_cases hv : ∃ k, (run s k).pos=p
    · exact Or.inr (visited h hv)
    have hn (k : Nat) : (run s k).pos≠p := fun he => hv ⟨k,he⟩
    obtain ⟨T,ht⟩ := h
    have hb := ht T (Nat.le_refl _)
    rw [board_unchanged_of_avoids s p T (fun k _ => hn k)] at hb
    exact Or.inl ⟨hb,hn⟩
  · rintro (⟨hb,hn⟩|⟨j,hj,rfl⟩)
    · exact ⟨0,fun n _ => (board_unchanged_of_avoids s p n (fun k _ => hn k)).trans hb⟩
    · exact ⟨j+1,fun n hn => retained hj hn⟩

theorem covered (hc : Covered f a) (h : Anchor f.toState p) :
    ∃ j, Scar f.toState j := by
  rcases (classify _ _).mp h with ⟨hb,hn⟩|⟨j,hj,_⟩
  · obtain ⟨k,_,he⟩ := hc p (of_decide_eq_true hb)
    exact False.elim (hn k he)
  exact ⟨j,hj⟩

theorem criterion : Law ↔ ∀ s : State, FiniteSupport s.board → ∃ p, Anchor s p := by
  constructor
  · intro h s hs
    obtain ⟨j,hj⟩ := global.mp h s hs
    exact ⟨_,(classify _ _).mpr (Or.inr ⟨j,hj,rfl⟩)⟩
  · intro h a
    apply (bounded a).mpr
    intro f hc
    obtain ⟨_,hp⟩ := h _ f.finiteSupport
    exact covered hc hp

theorem fixed : Law ↔ ∀ s : State, FiniteSupport s.board →
    ∀ K, ∃ T, ∃ xs : List Point, xs.Nodup ∧ xs.length=K ∧
      (∀ n≥T, ∀ p∈xs, (run s n).board p=true) := by
  constructor
  · intro h s hs K
    obtain ⟨T,_,xs,hd,hl,_,hb⟩ := supply.mp h s hs 0 K
    exact ⟨T,xs,hd,hl,fun n hn p hp => (hb n hn p hp).1⟩
  · intro h
    apply criterion.mpr
    intro s hs
    obtain ⟨T,xs,_,hl,hb⟩ := h s hs 1
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil xs (List.length_pos_iff.mp (by omega))
    exact ⟨p,T,fun n hn => hb n hn p hp⟩

theorem pale (hc : Covered f a) (hn : ¬∃ j, Scar f.toState j) : Pale f.toState := by
  intro p T
  apply Classical.byContradiction
  intro hf
  apply hn
  apply covered hc (p:=p)
  refine ⟨T,?_⟩
  intro n ht
  cases he : (run f.toState n).board p with
  | false => exact False.elim (hf ⟨n,ht,he⟩)
  | true => rfl

theorem alternative : ¬Law ↔
    ∃ a, ∃ x∈tree a, Pale (model x).toState ∧
      ∀ b≥a, ¬Bounded b ∧ Long (model x).toState b := by
  constructor
  · intro h
    have hu : ∃ a, ¬Bounded a := by
      apply Classical.byContradiction
      intro hf
      exact h (fun a => Classical.byContradiction (fun ha => hf ⟨a,ha⟩))
    obtain ⟨a,ha⟩ := hu
    obtain ⟨x,hx,hn,_⟩ := (failure a).mp ha
    have hc := (Exact.model_initial hx).2.2.1
    refine ⟨a,x,hx,pale hc hn,?_⟩
    intro b hb
    have hl := survives (hc.mono hb) hn
    exact ⟨divergent hl,hl⟩
  · rintro ⟨a,_,_,_,h⟩ hf
    exact (h a (Nat.le_refl _)).1 (hf a)

end LangtonsAnt.BlackCountBound.Sluice.Scars
