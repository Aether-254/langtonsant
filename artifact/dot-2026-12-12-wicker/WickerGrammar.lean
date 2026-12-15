import Std

/-!
# Ordinary finite context-free grammars over binary words

A grammar has an arbitrary finite list of rules. A left hand side
is one nonterminal; the right hand side may be any sentential list,
including the empty list. Rewriting may occur in any context.
There is no normal-form assumption.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 500000

abbrev Symbol (α : Type) := Sum α Bool
abbrev Phrase (α : Type) := List (Symbol α)

structure Grammar (α : Type) where
  start : α
  rules : List (α × Phrase α)

namespace Grammar
variable {α : Type}

inductive Derive (g : Grammar α) : Phrase α → Phrase α → Prop where
  | refl (s) : Derive g s s
  | replace {a : α} {p t : Phrase α} (l r : Phrase α)
      (allowed : (a,p)∈g.rules) (rest : Derive g (l++p++r) t) :
      Derive g (l++Sum.inl a::r) t

inductive Parse (g : Grammar α) : Phrase α → List Bool → Prop where
  | nil : Parse g [] []
  | terminal {b : Bool} {s x} (tail : Parse g s x) :
      Parse g (Sum.inr b::s) (b::x)
  | expand {a : α} {p s : Phrase α} {x y}
      (allowed : (a,p)∈g.rules) (child : Parse g p x) (tail : Parse g s y) :
      Parse g (Sum.inl a::s) (x++y)

def spells (g : Grammar α) (w : List Bool) :=
  g.Derive [Sum.inl g.start] (w.map Sum.inr)

variable {g : Grammar α} {u v t : Phrase α} {x y : List Bool}

theorem Derive.trans (a : g.Derive u v) (b : g.Derive v t) : g.Derive u t := by
  induction a with
  | refl => exact b
  | replace l r h _ ih => exact .replace l r h (ih b)

theorem Derive.in_context (a : g.Derive u v) (before after : Phrase α) :
    g.Derive (before++u++after) (before++v++after) := by
  induction a with
  | refl => exact .refl _
  | replace l r h _ ih =>
    simpa only [List.append_assoc,List.cons_append] using
      (Derive.replace (before++l) (r++after) h (by
        simpa only [List.append_assoc] using ih) :
        g.Derive ((before++l)++_::(r++after)) _)

theorem Derive.concat (a : g.Derive u v) (b : g.Derive t t') :
    g.Derive (u++t) (v++t') := by
  have l := a.in_context [] t
  have r := b.in_context v []
  simp only [List.nil_append,List.append_nil] at l r
  exact l.trans r

theorem Parse.emit (h : g.Parse u x) : g.Derive u (x.map Sum.inr) := by
  induction h with
  | nil => exact .refl _
  | @terminal b s w _ ih =>
    exact (Derive.refl [Sum.inr b]).concat ih
  | @expand a p s x y h _ _ ih jt =>
    rw [List.map_append]
    exact .replace [] s h (ih.concat jt)

theorem Parse.concat (a : g.Parse u x) (b : g.Parse v y) : g.Parse (u++v) (x++y) := by
  induction a with
  | nil => exact b
  | terminal _ ih => exact .terminal (ih)
  | expand h t _ _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .expand h t ih

theorem Parse.split (a : g.Parse (u++v) x) :
    ∃ w z, x=w++z ∧ g.Parse u w ∧ g.Parse v z := by
  induction u generalizing x with
  | nil => exact ⟨[],x,rfl,.nil,a⟩
  | cons b u ih =>
    rw [List.cons_append] at a
    cases a with
    | terminal h =>
      obtain ⟨w,z,rfl,d,e⟩ := ih h
      exact ⟨_::w,z,rfl,.terminal d,e⟩
    | @expand a p s y v h t f =>
      obtain ⟨w,z,rfl,d,e⟩ := ih f
      exact ⟨y++w,z,(List.append_assoc ..).symm,.expand h t d,e⟩

theorem Derive.pull (a : g.Derive u v) (b : g.Parse v x) : g.Parse u x := by
  induction a with
  | refl => exact b
  | replace l r h _ ih =>
    obtain ⟨w,z,rfl,d,e⟩ := (ih b).split
    obtain ⟨k,m,rfl,p,q⟩ := d.split
    rw [List.append_assoc]
    exact p.concat (.expand h q e)

theorem plain (g : Grammar α) (x : List Bool) : g.Parse (x.map Sum.inr) x := by
  induction x with
  | nil => exact .nil
  | cons b x ih => exact .terminal ih

theorem parse_iff : g.Parse u x ↔ g.Derive u (x.map Sum.inr) :=
  ⟨Parse.emit,fun a => a.pull (plain g x)⟩

#print axioms Derive.in_context
#print axioms Parse.emit
#print axioms Parse.split
#print axioms Derive.pull
#print axioms parse_iff
end Grammar
end LangtonsAnt.Pigment.Wicker
