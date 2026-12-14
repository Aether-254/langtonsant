import ConeCloud

/-!
# Horizontal ranks and four-site depth layers

The upper rank of p counts only sites strictly higher than p. A tie
may involve a large fraction of the patch. No sorting or tie-breaking
assumption is made.
-/

namespace LangtonsAnt.RangePower.Root.Cone.Bands
noncomputable section
open scoped Classical

def above (A : List Point) (p : Point) := count A (fun z => p.2 < z.2)

def below (A : List Point) (p : Point) := count A (fun z => z.2 < p.2)

def core (A : List Point) (h : Nat) (p : Point) : Prop :=
  p∈A ∧ 2*h ≤ above A p ∧ 2*h ≤ below A p

def layer (A : List Point) (h : Nat) (p : Point) : Prop :=
  core A h p ∧ ¬core A (h+1) p

def size (A : List Point) (h : Nat) := count A (core A h)

variable {p : Point} {A : List Point} {h : Nat} {P : Point → Prop}

theorem all_count (A : List Point) : count A (fun _ => True) = A.length := by
  simp [count]

private theorem marked (hc : 0 < count A P) : ∃ p∈A, P p := by
  induction A with
  | nil => simp [count] at hc
  | cons z xs ih =>
    by_cases hz : P z
    · exact ⟨z,by simp,hz⟩
    rw [cons,ite_eq_right hz] at hc
    obtain ⟨p,hp,he⟩ := ih hc
    exact ⟨p,List.mem_cons_of_mem _ hp,he⟩

private theorem extreme (f : Point → Int) (he : ∃ p∈A, P p) :
    ∃ p∈A, P p ∧ ∀ q∈A, P q → f q ≤ f p := by
  induction A with
  | nil => simp at he
  | cons z xs ih =>
    by_cases hk : ∃ p ∈ xs, P p
    · obtain ⟨p,hp,hm,hu⟩ := ih hk
      by_cases hz : P z ∧ f p ≤ f z
      · refine ⟨z,by simp,hz.1,?_⟩
        intro q hq hh
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Int.le_refl _
        · exact Int.le_trans (hu q hq hh) hz.2
      · refine ⟨p,List.mem_cons_of_mem _ hp,hm,?_⟩
        intro q hq hh
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Int.le_of_not_gt (fun ht => hz ⟨hh,Int.le_of_lt ht⟩)
        · exact hu q hq hh
    · obtain ⟨p,hp,hm⟩ := he
      have hz := (List.mem_cons.mp hp).resolve_right (fun hv => hk ⟨p,hv,hm⟩)
      subst z
      refine ⟨p,hp,hm,?_⟩
      intro q hq hh
      rw [(List.mem_cons.mp hq).resolve_right (fun hv => hk ⟨q,hv,hh⟩)]
      exact Int.le_refl _

theorem capacity (A : List Point) (h : Nat) : size A h ≤ A.length - 4*h := by
  by_cases he : 0 < size A h
  · obtain ⟨p,_,hp,hu⟩ := extreme (P:=core A h) (A:=A) (fun z => z.2) (marked he)
    obtain ⟨q,hq,hv,hl⟩ := extreme (P:=core A h) (A:=A) (fun z => -z.2) (marked he)
    have hm := hu q hq hv
    have hc := disjoint (P:=core A h) (Q:=fun z => z.2<q.2) (R:=fun z => z.2≤p.2) A
      (fun z hz => hu _ hz.1 hz) (fun _ hz => Int.le_trans (Int.le_of_lt hz) hm)
      (by intro z hz;have := hl z hz.1 hz;omega)
    have hd := disjoint (P:=fun z => z.2≤p.2) (Q:=fun z => p.2<z.2) (R:=fun _ => True) A
      (fun _ _ => trivial) (fun _ _ => trivial) (by intro z hz;omega)
    rw [all_count] at hd
    have ht := hp.2.1
    have hw := hv.2.2
    unfold above at ht
    unfold below at hw
    unfold size
    omega
  · omega

theorem partition (A : List Point) (h : Nat) :
    count A (layer A h) + size A (h+1) ≤ size A h := by
  unfold size
  apply disjoint _ (fun _ hz => hz.1)
  · intro p hp
    exact ⟨hp.1,by have := hp.2;omega,by have := hp.2;omega⟩
  · exact fun _ hz => hz.2

theorem exhaust (A : List Point) : core A 0 = (fun p => p∈A) := by
  funext p
  simp [core]

theorem size_zero (A : List Point) : size A 0 = A.length := by
  rw [size,exhaust]
  unfold count
  rw [List.filter_eq_self.mpr]
  intro p hp
  exact @decide_eq_true _ (Classical.propDecidable _) hp

end
end LangtonsAnt.RangePower.Root.Cone.Bands
