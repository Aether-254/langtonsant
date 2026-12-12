"""Print the Return declarations in StripFourTrie.lean.

This discovery search is not trusted by the proof: Lean verifies both
closure and the paired height directly from the resulting binary trie.
Python 3, standard library only.
"""


def row_step(mask, parity, down, half):
    """A vertical arrival and the following two moves, or a side exit."""
    x = parity + 2 * half
    y = x + (-1 if ((mask >> x) & 1) ^ down else 1)
    if not 0 <= y < 4:
        return None
    new_down = (y > x) ^ ((mask >> y) & 1)
    return mask ^ (1 << x) ^ (1 << y), new_down, y // 2


def extend(parity, upper):
    """Prefix trie of completed excursions; each letter packs entry and exit."""
    result = {}

    def scan(mask, down, request, child, origin, dest, depth):
        assert depth < 64
        for half in (0, 1):
            if down:
                # This step is the answer to a previously emitted request.
                rest = child.get(2 * request + half)
                if rest is None:
                    continue
                first = origin
            else:
                rest = child
                first = half
            step = row_step(mask, parity, down, half)
            if step is None:
                continue
            new_mask, descending, out = step
            if descending:
                after = dest.setdefault(2 * first + out, {})
                scan(new_mask, False, None, rest, None, after, depth + 1)
            else:
                scan(new_mask, True, out, rest, first, dest, depth + 1)

    for mask in range(16):
        scan(mask, False, None, upper, None, result, 0)
    return result


def binary(trie):
    """Split letters into bits, allowing the final entry to stay unmatched."""
    result = {0: {}, 1: {}}
    for code, sub in trie.items():
        result[code // 2][code % 2] = binary(sub)
    return result


def emit(trie):
    """Share identical suffixes, in canonical child-before-parent order."""
    names = {}

    def name(t):
        if t is None:
            return ".dead"
        children = name(t.get(0)), name(t.get(1))
        if children not in names:
            tag = f"n{len(names) + 1}"
            names[children] = tag
            print(f"private def {tag} : Trie := .fork {children[0]} {children[1]}")
        return names[children]

    root = name(trie)
    print(f"def root : Trie := {root}")


def main():
    current = ({}, {})
    for _ in range(32):
        nxt = extend(0, current[1]), extend(1, current[0])
        if nxt == current:
            emit(binary(current[0]))
            return
        current = nxt
    raise RuntimeError("return languages did not stabilize")


if __name__ == "__main__":
    main()
