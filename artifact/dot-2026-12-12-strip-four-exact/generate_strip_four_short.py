"""Recreate the two short-height tariff tables, one at a time.

Print a table with '-B generate_strip_four_short.py low' or '... high'.
The admission and local correctness theorems are proved in Lean.
"""

import sys

from generate_strip_four_rates import admissible, emit, prices, row_costs


def build(allowed):
    edges = row_costs(allowed)
    free = prices(allowed, edges)[0]

    def step(previous):
        result = dict.fromkeys(allowed, 256)
        for (lower, upper), spent in edges.items():
            result[lower] = min(result[lower], previous[upper] + 34 - spent)
        return result

    # A nonzero low index is one plus the exact lower depth. The
    # dummy column at zero makes the generic transition check total.
    low = [dict.fromkeys(allowed, 256), dict.fromkeys(allowed, 256)]
    low[1][()] = 0
    for _ in range(11):
        low.append(step(low[-1]))

    # The high index counts remaining depth before reaching 12 rows.
    # Its terminal price pays the short-height correction at the empty word.
    maximum = [0, 2, 18, 28, 46, 64, 86, 104, 146, 156, 206, 224, 266]
    high = [{w: free[w] + 8 for w in allowed}]
    for i in range(1, 13):
        table = step(high[-1])
        height = 12 - i
        table[()] = min(table[()], 150 + maximum[height] - 34 * height)
        high.append(table)
    return {"low": low, "high": high}


if __name__ == "__main__":
    words = admissible()
    emit(words, build(words)[sys.argv[1]])
