"""Find the five-column prices. The kernel checks every legal move.

A state is (mask, pending). A negative pending index means the ant is
below the row. Otherwise pending encodes (a, b), the last entry from
below and exit above. A return from above discharges b; a return to
below discharges a. The inequality for each edge is

    price(start) >= price(end) + lower charge - upper charge.

All prices must be nonnegative because a walk can stop at any time.
"""


def hop(mask, parity, down, x):
    i = 2 * x + parity
    j = i + (-1 if ((mask >> i) & 1) ^ down else 1)
    if not 0 <= j < 5:
        return None
    exit_down = (j > i) ^ ((mask >> j) & 1)
    return mask ^ (1 << i) ^ (1 << j), exit_down, j // 2


def weight(parity, a, b):
    i = 2 * a + parity
    j = 2 * b + (1 - parity)
    return 1 if abs(i - j) == 1 else 5


def graph(p):
    entries, exits = 3 - p, 2 + p
    for mask in range(32):
        for pending in range(-1, 6):
            for x in range(entries):
                step = hop(mask, p, pending >= 0, x)
                if step is None:
                    continue
                target, down, y = step
                a = x if pending < 0 else pending // exits
                next_pending = -1 if down else a * exits + y
                gain = weight(p, a, y) if down else 0
                if pending >= 0:
                    gain -= weight(1 - p, pending % exits, x)
                yield (mask, pending), (target, next_pending), gain


def prices(p):
    edges = list(graph(p))
    values = {(m, i): 0 for m in range(32) for i in range(-1, 6)}
    for _ in range(len(values)):
        changed = False
        for start, end, gain in edges:
            if values[start] < values[end] + gain:
                values[start] = values[end] + gain
                changed = True
        if not changed:
            return values
    raise ValueError("positive cycle")


if __name__ == "__main__":
    for p in range(2):
        values = prices(p)
        for m in range(32):
            bits = ",".join(str(bool((m >> i) & 1)).lower() for i in range(5))
            costs = ", ".join(str(values[m, i]) for i in range(-1, 6))
            print(f"  | {str(bool(p)).lower()}, ⟨{bits}⟩ => ⟨{costs}⟩")
