"""Recreate the price declarations in StripFourRates.lean, on stdout.

Both this file and generate_strip_four_trie.py are search tools. The
proof checks every admissible word and all local inequalities in Lean;
neither Python generator is part of the verification procedure.
"""

from generate_strip_four_trie import binary, extend, row_step


def words(tree, prefix=()):
    yield prefix
    for letter, following in tree.items():
        yield from words(following, prefix + (letter,))


def admissible():
    """Crossings seen from both sides. A word includes its first entry."""
    current = ({}, {})
    for _ in range(32):
        nxt = extend(0, current[1]), extend(1, current[0])
        if nxt == current:
            universe = set(words(binary(current[0])))
            return {w for w in universe if tuple(1 - x for x in w[1:]) in universe}
        current = nxt
    raise RuntimeError("return languages did not stabilize")


def row_costs(allowed):
    """Maximum departures in a row, indexed by its lower and upper words."""
    costs = {}

    def record(lower, upper, spent):
        key = lower, upper
        costs[key] = max(costs.get(key, 0), spent)

    def scan(mask, below, lower, upper, spent):
        record(lower, upper, spent)
        for half in (0, 1):
            lo = lower + (half,) if below else lower
            hi = upper if below else upper + (1 - half,)
            if lo not in allowed or hi not in allowed:
                continue
            move = row_step(mask, 0, not below, half)
            # A last horizontal step counts only if it stays in the strip.
            record(lo, hi, spent + int(move is not None))
            if move is None:
                continue
            new_mask, down, out = move
            if down:
                lo += (out,)
            else:
                hi += (1 - out,)
            if lo in allowed and hi in allowed:
                scan(new_mask, down, lo, hi, spent + 2)

    for mask in range(16):
        scan(mask, True, (), (), 0)
    return costs


def prices(allowed, edges):
    """Least saving 34*height - elapsed, with a minimum height 0,...,12."""
    def extend_price(previous):
        result = dict.fromkeys(allowed, 256)
        for (lower, upper), spent in edges.items():
            result[lower] = min(result[lower], 34 - spent + previous[upper])
        return result

    initial = dict.fromkeys(allowed, 256)
    initial[()] = 0
    for _ in range(40):
        candidate = extend_price(initial)
        candidate[()] = 0
        if candidate == initial:
            break
        initial = candidate
    else:
        raise RuntimeError("base prices did not stabilize")

    table = [initial]
    for _ in range(12):
        table.append(extend_price(table[-1]))
    return table


def emit(allowed, table):
    prices_seen = {}
    nodes = {}

    def name(word):
        if word not in allowed:
            return ".dead"
        values = tuple(column[word] for column in table)
        if values not in prices_seen:
            tag = f"f{len(prices_seen) + 1}"
            prices_seen[values] = tag
            print(f"private def {tag} : Price := fun i => match i with")
            cases = " ".join(f"| {i} => {x}" for i, x in enumerate(values[:-1]))
            print(f"  {cases} | _ => {values[-1]}")
        price = prices_seen[values]
        left, right = name(word + (0,)), name(word + (1,))
        node = price, left, right
        if node not in nodes:
            tag = f"t{len(nodes) + 1}"
            nodes[node] = tag
            print(f"private def {tag} : Rate := .node {price} {left} {right}")
        return nodes[node]

    print("def rate : Rate := " + name(()))


if __name__ == "__main__":
    allowed = admissible()
    emit(allowed, prices(allowed, row_costs(allowed)))
