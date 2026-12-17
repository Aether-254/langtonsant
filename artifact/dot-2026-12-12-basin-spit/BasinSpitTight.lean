import BasinSpitBalance

/-!
# Conditional equality: disjoint pairs with five phases apiece

The empty circle satisfies the equality vacuously. No realization
of the nonempty case is asserted.
-/
namespace LangtonsAnt.Basin.Spit
open Grid Gulf Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem total_twos {v : List Nat} (u : ∀ m, m∈v → m=2) :
    v.sum=2*v.length := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    have q := ih (fun _ a => u _ (List.mem_cons_of_mem _ a))
    rw [List.sum_cons,List.length_cons,u i List.mem_cons_self]
    omega

theorem five {f : Int → List Nat} (u : ∀ t, t∈l → 5≤(f t).length) :
    5*l.length ≤ (l.flatMap f).length ∧
    ((l.flatMap f).length=5*l.length → ∀ t, t∈l → (f t).length=5) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨v,t⟩ := ih (fun _ a => u _ (List.mem_cons_of_mem _ a))
    have w := u c List.mem_cons_self
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    refine ⟨by omega,?_⟩
    intro eq x hx
    rcases List.mem_cons.mp hx with e|e
    · rw [e];omega
    exact t (by omega) _ e

theorem pairs (a : 0<k) (p : Profile s q P k r d)
    (u : (columns s q P k r).Nodup) (g : ¬Full k (columns s q P k r))
    (z : imbalance k (columns s q P k r)=0)
    (e : 2*(Lagoon.matching s q P k r d).length=5*(columns s q P k r).length) :
    (columns s q P k r).length=2*(starts k (columns s q P k r)).length ∧
    (∀ c, c∈starts k (columns s q P k r) →
      extent k (columns s q P k r) c=2 ∧
      (Strand.bill s q P k r d c 2).length=5) := by
  have h := residues s q P a r
  have t := total_twos (v:=widths k (columns s q P k r)) (rigid z)
  rw [total h u g,show (widths k (columns s q P k r)).length=
    (starts k (columns s q P k r)).length from List.length_map _] at t
  have b (c : Int) (hc : c∈starts k (columns s q P k r)) :
      extent k (columns s q P k r) c=2 :=
    rigid (v:=widths k (columns s q P k r)) z _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have v (c : Int) (hc : c∈starts k (columns s q P k r)) :
      5≤(share s q P k r d c).length := by
    have m := maximal h hc
    have y := p.plain _ _ m.pos (Nat.le_of_lt m.short) m.slab
    rw [b c hc] at y
    rw [share,b c hc]
    exact y
  have j := (complete a u g d).length_eq
  unfold accounts at j
  refine ⟨t,?_⟩
  intro c hc
  have y := (five v).2 (by omega) c hc
  rw [share,b c hc] at y
  exact ⟨b c hc,y⟩

theorem empty (u : columns s q P k r=[]) (d : Int) :
    Lagoon.matching s q P k r d=[] := by
  apply Classical.byContradiction
  intro e
  obtain ⟨_,h⟩ := List.exists_mem_of_ne_nil _ e
  have t := (Lagoon.member.mp h).2.2
  rw [u] at t
  exact List.not_mem_nil t

end LangtonsAnt.Basin.Spit
