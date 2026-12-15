import WickerParse

/-!
# Label charge in the original grammar

All suffixes are counted with multiplicity, even for duplicate or
unreachable rules. We charge one per production plus every symbol
on its right hand side, and two for the start phrase.
-/
namespace LangtonsAnt.Pigment.Wicker.Grammar
variable {α : Type}

def weight (g : Grammar α) := 2 + (g.rules.map fun r => r.2.length+1).sum

theorem tail_count (s : Phrase α) : (tails s).length=s.length+1 := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [tails,List.length_cons,ih,List.length_cons]

theorem rule_count (rs : List (α × Phrase α)) :
    (rs.flatMap fun r => tails r.2).length=(rs.map fun r => r.2.length+1).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,tail_count,ih,List.map_cons,List.sum_cons]

theorem label_count (g : Grammar α) : g.labels.length=g.weight := by
  rw [labels,List.length_append,tail_count,rule_count];rfl

#print axioms tail_count
#print axioms rule_count
#print axioms label_count
end LangtonsAnt.Pigment.Wicker.Grammar
